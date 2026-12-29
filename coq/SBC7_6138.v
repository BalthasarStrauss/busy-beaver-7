(* SBC7_6138.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6138) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6138_00 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LE0RD_1LB---_1RF0LC_0RB1LA_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6138_01 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LE0RD_1LB---_1RF0LC_0RB1LA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101101 d1a=1 *)
Lemma sbc7_6138_02 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LE1LD_0RE0LB_1RA1RF_1RG---_0LC1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6138_03 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LE1RD_1LE---_0RF0LC_0RB1LA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6138_04 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LE1RD_1LE---_0RF0LC_0RB1LA_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6138_05 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LE1RD_1LE---_1RF0LC_0RB1LA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6138_06 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LE1RD_1LE---_1RF0LC_0RB1LA_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6138_07 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LF1RD_1RE0RB_0RC1LA_0LD0RE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6138_08 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LF1RD_1RE1LF_0RC1LA_0LD0RE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6138_09 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LG1LD_0LE---_0RF0LB_1LB1RG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LG_1RG1RD_0RE---_0LF0RB_1RB1LG_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6138_10 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RA1LD_0LE1LD_1RE1RA_1RC0RE_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_6138_11 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RB0RD_1LE---_1LF0LB_1LC0LE_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LG_1LB0LD_1RE---_1RF0RB_1RC0RE_1LA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_6138_12 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RB0RD_1LE---_1LF0LB_1LC0LE_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LG_1LB0LD_1RE---_1RF0RB_1RC0RE_1LA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6138_13 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RD0LD_0RE0LF_1LB1RC_0RA1LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6138_14 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RD1LB_0RE1LA_1LF1RC_0LC0RD_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
