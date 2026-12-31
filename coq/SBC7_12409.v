(* SBC7_12409.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12409) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12409_00 : ~halts (TM_from_str "1RB1RG_1LC1LD_0RG1LD_0LE1LF_0LF1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_0LG1RD_0RE1RF_0RF1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_12409_01 : ~halts (TM_from_str "1RB1RG_1LC1LD_0RG1LD_0LE1LF_1LF1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_0LG1RD_0RE1RF_1RF1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12409_02 : ~halts (TM_from_str "1RB1RG_1LC1LD_1LD1LD_0LE1LF_1RC1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1RD1RD_0RE1RF_1LC1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12409_03 : ~halts (TM_from_str "1RB1RG_1LC1LD_1LD1LD_0LE1LF_1RE1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1RD1RD_0RE1RF_1LE1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_12409_04 : ~halts (TM_from_str "1RB1RG_1LC1LD_1LF0RD_1LF1LE_1LC---_1RG0LB_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1RF0LD_1RF1RE_1RC---_1LG0RB_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12409_05 : ~halts (TM_from_str "1RB1RG_1LC1LD_1LF1LD_0LE1LF_0RA1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1RF1RD_0RE1RF_0LA1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12409_06 : ~halts (TM_from_str "1RB1RG_1LC1LD_1LF1LD_0LE1LF_0RC1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1RF1RD_0RE1RF_0LC1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12409_07 : ~halts (TM_from_str "1RB1RG_1LC1LD_1LF1LD_0LE1LF_1LB1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1RF1RD_0RE1RF_1RB1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12409_08 : ~halts (TM_from_str "1RB1RG_1LC1LD_1LF1LD_0LE1LF_1LF1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1RF1RD_0RE1RF_1RF1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12409_09 : ~halts (TM_from_str "1RB1RG_1LC1LD_1LF1LD_0LE1LF_1RD1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1RF1RD_0RE1RF_1LD1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_12409_10 : ~halts (TM_from_str "1RB1RG_1LC1LD_1LF1LD_0RE0LE_0RB0RF_1RA0LB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1RF1RD_0LE0RE_0LB0LF_1LA0RB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12409_11 : ~halts (TM_from_str "1RB1RG_1LC1LD_1LG1LD_0LE0LF_0RA1LB_1RE---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1RG1RD_0RE0RF_0LA1RB_1LE---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12409_12 : ~halts (TM_from_str "1RB1RG_1LC1LD_1LG1LD_0LE1LF_0RA1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1RG1RD_0RE1RF_0LA1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12409_13 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RB1LD_0LE0LF_0RA1LB_1RE---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1LB1RD_0RE0RF_0LA1RB_1LE---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12409_14 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RB1LD_0LE1LF_0RA1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1LB1RD_0RE1RF_0LA1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
