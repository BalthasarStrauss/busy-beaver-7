(* SBC7_3987.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3987) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3987_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RE0RA_1RB0RE_1LG1LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RB_0LE0LA_1LB0LE_1RG1RD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3987_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RE0RA_1RB0RE_1LG1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RB_0LE0LA_1LB0LE_1RG1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_3987_02 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RE0RA_1RC0RA_1LG1LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RB_0LE0LA_1LC0LA_1RG1RD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_3987_03 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RE0RA_1RC0RA_1LG1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RB_0LE0LA_1LC0LA_1RG1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3987_04 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RE0RE_1RB0RA_1LG0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RB_0LE0LE_1LB0LA_1RG0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_3987_05 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RE0RE_1RB0RA_1LG0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RB_0LE0LE_1LB0LA_1RG0LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3987_06 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RE0RE_1RB0RA_1LG1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RB_0LE0LE_1LB0LA_1RG1RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3987_07 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RE0RE_1RB0RA_1LG1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RB_0LE0LE_1LB0LA_1RG1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3987_08 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RE0RE_1RB0RE_1LG0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RB_0LE0LE_1LB0LE_1RG0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3987_09 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RE0RE_1RB0RE_1LG0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RB_0LE0LE_1LB0LE_1RG0LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3987_10 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RE0RE_1RB0RE_1LG1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RB_0LE0LE_1LB0LE_1RG1RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3987_11 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RE0RE_1RB0RE_1LG1LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RB_0LE0LE_1LB0LE_1RG1RD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3987_12 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RE0RE_1RB0RE_1LG1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RB_0LE0LE_1LB0LE_1RG1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_3987_13 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RE1LD_1RB0RA_1LG0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RB_0LE1RD_1LB0LA_1RG0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_3987_14 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RE1LD_1RB0RA_1LG0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RB_0LE1RD_1LB0LA_1RG0LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.
