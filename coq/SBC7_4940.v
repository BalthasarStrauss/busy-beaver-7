(* SBC7_4940.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4940) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4940_00 : ~halts (TM_from_str "1RB0RB_0LC0RG_---1RD_1LE1RG_1RD0LF_1LE1LF_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4940_01 : ~halts (TM_from_str "1RB0RB_0LC0RG_0LB1RD_1LE0RF_1RF0LD_0RA0RA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4940_02 : ~halts (TM_from_str "1RB0RB_0LC0RG_0LC1RD_1LE0RF_1RF0LD_0RA0RA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4940_03 : ~halts (TM_from_str "1RB0RB_0LC0RG_0LE1RD_1RE0LF_1LD0RA_0RC0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4940_04 : ~halts (TM_from_str "1RB0RB_0LC0RG_0LE1RD_1RE0LF_1LD0RA_0RC0RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4940_05 : ~halts (TM_from_str "1RB0RB_0LC0RG_0LE1RD_1RE0LF_1LD0RA_1LD0RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4940_06 : ~halts (TM_from_str "1RB0RB_0LC0RG_0LF1RD_1RE0LF_1LD0RA_1LD0RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4940_07 : ~halts (TM_from_str "1RB0RB_0LC0RG_0RD1LC_1LE1RA_0LF---_1RG0LC_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4940_08 : ~halts (TM_from_str "1RB0RB_0LC0RG_1LG0LD_0LE---_0RF1LB_1LA1RF_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0LG_1RG0RD_0RE---_0LF1RB_1RA1LF_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4940_09 : ~halts (TM_from_str "1RB0RB_0LC0RG_1LG0LD_0LE1RF_0RF1LB_1LA---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0LG_1RG0RD_0RE1LF_0LF1RB_1RA---_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_4940_10 : ~halts (TM_from_str "1RB0RB_0LC0RG_1RA1LD_0LE1RE_0RF0LD_1LB---_0RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_4940_11 : ~halts (TM_from_str "1RB0RB_0LC0RG_1RA1LD_0LE1RE_0RF0RD_1LB---_0RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_4940_12 : ~halts (TM_from_str "1RB0RB_0LC0RG_1RA1LD_0LE1RE_1RD0RF_1LB---_0RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4940_13 : ~halts (TM_from_str "1RB0RB_0LC0RG_1RE1LD_0LE0RA_0RF0LG_1LG0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0LG_1LE1RD_0RE0LA_0LF0RG_1RG0LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4940_14 : ~halts (TM_from_str "1RB0RB_0LC0RG_1RE1LD_1LB1RE_0RD1LF_0LB0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0LG_1LE1RD_1RB1LE_0LD1RF_0RB0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
