(* SBC7_3941.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3941) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_3941_00 : ~halts (TM_from_str "1RB0LF_1LB0LC_0LD0RE_1RE0LA_0RF---_0RG1RE_0LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3941_01 : ~halts (TM_from_str "1RB0LF_1LB0LC_0LD1LG_1RE0LA_0RF---_0RG0RE_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3941_02 : ~halts (TM_from_str "1RB0LF_1LB0LC_0LD1RC_1RE0LA_0RF---_0RG0RE_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3941_03 : ~halts (TM_from_str "1RB0LF_1LB0LC_1LA1RD_0RE0LB_1RB0RA_1LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1RA1LD_0LE0RB_1LB0LA_1RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3941_04 : ~halts (TM_from_str "1RB0LF_1LB0LC_1LA1RD_0RE0LB_1RB0RA_1LC1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1RA1LD_0LE0RB_1LB0LA_1RC1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3941_05 : ~halts (TM_from_str "1RB0LF_1LB0LC_1LA1RD_0RE0LB_1RB0RA_1LC1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1RA1LD_0LE0RB_1LB0LA_1RC1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3941_06 : ~halts (TM_from_str "1RB0LF_1LB0LC_1LA1RD_0RE0LB_1RB0RA_1LC1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1RA1LD_0LE0RB_1LB0LA_1RC1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3941_07 : ~halts (TM_from_str "1RB0LF_1LB0LC_1LA1RD_0RE0LB_1RB0RE_1LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1RA1LD_0LE0RB_1LB0LE_1RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3941_08 : ~halts (TM_from_str "1RB0LF_1LB0LC_1LA1RD_0RE0LB_1RB0RE_1LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1RA1LD_0LE0RB_1LB0LE_1RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3941_09 : ~halts (TM_from_str "1RB0LF_1LB0LC_1LA1RD_0RE0LB_1RB0RE_1LC1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1RA1LD_0LE0RB_1LB0LE_1RC1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3941_10 : ~halts (TM_from_str "1RB0LF_1LB0LC_1LA1RD_0RE0LB_1RB0RE_1LC1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1RA1LD_0LE0RB_1LB0LE_1RC1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3941_11 : ~halts (TM_from_str "1RB0LF_1LB0LC_1LA1RD_0RE0LB_1RB0RE_1LC1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1RA1LD_0LE0RB_1LB0LE_1RC1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3941_12 : ~halts (TM_from_str "1RB0LF_1LB0LC_1LA1RD_0RE0LB_1RB0RE_1LC1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1RA1LD_0LE0RB_1LB0LE_1RC1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3941_13 : ~halts (TM_from_str "1RB0LF_1LB0LC_1LA1RD_0RE0LB_1RB0RG_1LC0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1RA1LD_0LE0RB_1LB0LG_1RC0LA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3941_14 : ~halts (TM_from_str "1RB0LF_1LB0LC_1LA1RD_0RE0LB_1RB0RG_1LC0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1RA1LD_0LE0RB_1LB0LG_1RC0LE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
