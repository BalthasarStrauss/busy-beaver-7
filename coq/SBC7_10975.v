(* SBC7_10975.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10975) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10975_00 : ~halts (TM_from_str "1RB1RC_0RC0LA_1LD1RF_0LA0RE_0RC0LC_0RD0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10975_01 : ~halts (TM_from_str "1RB1RC_0RC0LB_0RD1RE_1LE0RG_0LF---_1RG0LC_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10975_02 : ~halts (TM_from_str "1RB1RC_0RC0LB_1LD1RF_0LA0RE_0RC0LC_0RD1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10975_03 : ~halts (TM_from_str "1RB1RC_0RC0LC_0LD1RG_0RE1LF_1LF---_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10975_04 : ~halts (TM_from_str "1RB1RC_0RC0LC_0LD1RG_0RE1LF_1LF---_0LA0RB_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10975_05 : ~halts (TM_from_str "1RB1RC_0RC0LC_0RD1RB_1LD1LE_0LF0LG_1LA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RC_0LD1LB_1RD1RE_0RF0RG_1RA0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10975_06 : ~halts (TM_from_str "1RB1RC_0RC0LC_0RD1RB_1LD1LE_0LF0LG_1LA0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RC_0LD1LB_1RD1RE_0RF0RG_1RA0RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10975_07 : ~halts (TM_from_str "1RB1RC_0RC0LC_0RD1RB_1LD1LE_0LF0LG_1LA0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RC_0LD1LB_1RD1RE_0RF0RG_1RA0RD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10975_08 : ~halts (TM_from_str "1RB1RC_0RC0LC_0RD1RB_1LD1LE_0LF0LG_1LA0LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RC_0LD1LB_1RD1RE_0RF0RG_1RA0RD_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10975_09 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD0LE_0LA0RB_0RF---_1RG---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10975_10 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD0LE_0LA0RB_0RF---_1RG1RA_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_10975_11 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD0RA_0LE1LG_1RB1LF_0LC0LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RC_1RD0LA_0RE1RG_1LB1RF_0RC0RC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_10975_12 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD0RA_0LE1LG_1RB1LF_0LC1LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RC_1RD0LA_0RE1RG_1LB1RF_0RC1RA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_10975_13 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD0RA_0LE1LG_1RB1LF_0LC1LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RC_1RD0LA_0RE1RG_1LB1RF_0RC1RE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_10975_14 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD0RA_0LE1LG_1RB1LF_1RE0LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RC_1RD0LA_0RE1RG_1LB1RF_1LE0RC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1] [0;1;0] 15000%N. Qed.
