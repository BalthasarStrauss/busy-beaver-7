(* SBC7_10386.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10386) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10386_00 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE0LD_0LC---_1RB0RA_1RG1LG_0LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE0RD_0RC---_1LB0LA_1LG1RG_0RE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10386_01 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE0LD_0LC---_1RB0RA_1RG1LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE0RD_0RC---_1LB0LA_1LG1RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10386_02 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE0LD_0LC---_1RB0RA_1RG1LG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE0RD_0RC---_1LB0LA_1LG1RG_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10386_03 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE0LD_0LC0RA_1RB0LA_0RA0LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE0RD_0RC0LA_1LB0RA_0LA0RA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10386_04 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE0LD_0LC0RA_1RB0LA_0RA0LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE0RD_0RC0LA_1LB0RA_0LA0RE_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10386_05 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE0LD_0LC0RE_1RB0LA_0RA0LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE0RD_0RC0LE_1LB0RA_0LA0RA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10386_06 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE0LD_0LC0RE_1RB0LA_0RA0LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE0RD_0RC0LE_1LB0RA_0LA0RE_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10386_07 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE0LD_0RB---_1RB0LB_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE0RD_0LB---_1LB0RB_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10386_08 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE0LD_0RB---_1RB0LB_1RB0RA_0LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE0RD_0LB---_1LB0RB_1LB0LA_0RG1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10386_09 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE0LD_0RB0LB_1LA---_1RA0RB_1LC1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10386_10 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE0LD_0RB0LB_1LA---_1RA0RB_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10386_11 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE0LD_0RB0LG_1LA---_1RA0RB_1LC1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10386_12 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE0LD_0RB0LG_1LA---_1RA0RB_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10386_13 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE0LD_0RB1LA_0RD0LB_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE0RD_0LB1RA_0LD0RB_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10386_14 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE0RD_0RB0RB_1LA0LB_1RD1RC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.
