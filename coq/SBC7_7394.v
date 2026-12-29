(* SBC7_7394.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7394) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7394_00 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0RF_1LA0LB_0RF0RG_1LB1RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0LF_1RA0RB_0LF0LG_1RB1LE_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7394_01 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0RF_1LA0LB_0RF0RG_1LB1RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0LF_1RA0RB_0LF0LG_1RB1LE_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7394_02 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0RF_1LA0LB_0RF1LG_1LB1RE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0LF_1RA0RB_0LF1RG_1RB1LE_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7394_03 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0RF_1LA0LB_0RF1RG_1LB1RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0LF_1RA0RB_0LF1LG_1RB1LE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7394_04 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0RF_1LA0LB_1RA---_1LB1RG_0RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0LF_1RA0RB_1LA---_1RB1LG_0LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7394_05 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0RF_1LA0LB_1RA---_1LB1RG_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0LF_1RA0RB_1LA---_1RB1LG_0LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7394_06 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0RF_1LA0LG_0RF0RE_1LB1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0LF_1RA0RG_0LF0LE_1RB1LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7394_07 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0RF_1LA0LG_0RF0RE_1LG1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0LF_1RA0RG_0LF0LE_1RG1LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7394_08 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0RG_1LA0LB_0RF1LG_1LB1RE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0LG_1RA0RB_0LF1RG_1RB1LE_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7394_09 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1LD_1LA0LG_0RF0RE_1LB1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD1RD_1RA0RG_0LF0LE_1RB1LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7394_10 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1LD_1LA0LG_0RF0RE_1LG1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD1RD_1RA0RG_0LF0LE_1RG1LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7394_11 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1LG_1LA0LB_0RF0RE_1LB1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD1RG_1RA0RB_0LF0LE_1RB1LE_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7394_12 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1RB_1LA0RG_0RF0LB_0RB1RD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7394_13 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1RB_1LA0RG_0RF0LB_0RB1RD_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7394_14 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1RD_1LA0RF_1RD---_0RG0LC_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD1LD_1RA0LF_1LD---_0LG0RC_1RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
