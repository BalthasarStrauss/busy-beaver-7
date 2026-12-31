(* SBC7_12001.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12001) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12001_00 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RE1LD_0LB1RF_0RA0RE_---0RB_1LC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12001_01 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RE1LD_0LB1RF_0RA0RE_---0RB_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12001_02 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RE1LD_0LB1RF_0RA0RE_---0RB_1LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12001_03 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RE1LD_0LB1RF_0RA0RE_---0RB_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12001_04 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RE1LD_0LB1RF_0RA0RE_---0RB_1LG1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12001_05 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RE1LD_0LB1RF_0RA0RE_---0RB_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12001_06 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RE1LD_0LB1RF_0RA0RE_---0RB_1RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12001_07 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RF1LD_0LE0LB_1LC1LB_1LE0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RG_1LF1RD_0RE0RB_1RC1RB_1RE0LA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12001_08 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RF1LD_0LE0LB_1LC1LE_1LE0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RG_1LF1RD_0RE0RB_1RC1RE_1RE0LA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12001_09 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RF1LD_0LE0LB_1LC1LE_1RE0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RG_1LF1RD_0RE0RB_1RC1RE_1LE0LA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12001_10 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RF1LD_0LE0RA_1LC1LB_1LE0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RG_1LF1RD_0RE0LA_1RC1RB_1RE0LA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12001_11 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RF1LD_0LE1RB_1LC1LB_1LE0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RG_1LF1RD_0RE1LB_1RC1RB_1RE0LA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12001_12 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RF1LD_1LE---_1LF1LF_0LB0RA_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RG_1LF1RD_1RE---_1RF1RF_0RB0LA_1RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12001_13 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RF1LD_1LE---_1LF1LF_0LB0RA_1LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RG_1LF1RD_1RE---_1RF1RF_0RB0LA_1RE1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12001_14 : ~halts (TM_from_str "1RB1RF_1LC0RA_---0LD_0LE1LD_1RE1RF_0RG0RB_0LB1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
