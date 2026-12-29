(* SBC7_6352.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6352) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6352_00 : ~halts (TM_from_str "1RB0RF_1LC1LD_0RD0LB_1RA1LE_1RC0RG_1RE---_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_6352_01 : ~halts (TM_from_str "1RB0RF_1LC1LD_1LE0RD_1RA0LC_1LD0LG_1LC1RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RD_1RE0LD_1LA0RC_1RD0RG_1RC1LA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_6352_02 : ~halts (TM_from_str "1RB0RF_1LC1LD_1LG1LA_1RE1RD_1LC0RG_---0LB_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_6352_03 : ~halts (TM_from_str "1RB0RF_1LC1LD_1LG1LA_1RE1RD_1LC0RG_---0LE_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_6352_04 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RA1RB_1LB0LE_1LD0RC_0RG1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RD_1LA1LB_1RB0RE_1RD0LC_0LG1LD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_6352_05 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RA1RB_1LB0LE_1LD0RC_0RG1RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RD_1LA1LB_1RB0RE_1RD0LC_0LG1LD_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_6352_06 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RA1RB_1LB0LE_1LD0RC_1RG1RD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RD_1LA1LB_1RB0RE_1RD0LC_1LG1LD_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6352_07 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RD0LB_0LA0RE_1RA1RF_0RD0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6352_08 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RD0LB_0LA0RE_1RA1RF_0RD0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6352_09 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RD0LB_0LA0RE_1RA1RF_0RD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6352_10 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RD0LB_0LA0RE_1RA1RF_0RD1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6352_11 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RD0LB_0LE0RE_1RA0RG_0RD1RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6352_12 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RD0LB_0LE0RE_1RA1RB_0RD1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6352_13 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RD0LB_0LE0RE_1RA1RG_0RD1RC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6352_14 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RD0LB_0LG0RE_1RA0LB_0RD---_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
