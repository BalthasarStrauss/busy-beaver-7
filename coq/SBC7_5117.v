(* SBC7_5117.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5117) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5117_00 : ~halts (TM_from_str "1RB0RC_0LA1LC_1RD0RA_1LE1RA_0LF0LE_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RC_1LD0LA_1RE1LA_0RF0RE_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5117_01 : ~halts (TM_from_str "1RB0RC_0LA1LC_1RD0RC_1LE1RA_1LF0LE_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RC_1LD0LC_1RE1LA_1RF0RE_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5117_02 : ~halts (TM_from_str "1RB0RC_0LA1LC_1RD0RF_0LE1LD_1RF1LD_0RG1RA_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5117_03 : ~halts (TM_from_str "1RB0RC_0LA1LC_1RD0RF_0LE1LD_1RF1LD_1RG1RA_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100100 d1a=1 *)
Lemma sbc7_5117_04 : ~halts (TM_from_str "1RB0RC_0LA1LD_1RD0LE_0RE0LG_1LF0RB_1LG---_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RD_1LD0RE_0LE0RG_1RF0LB_1RG---_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5117_05 : ~halts (TM_from_str "1RB0RC_0LA1LD_1RD0LF_1LE0RA_1LC0LD_1LG0RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RD_1LD0RF_1RE0LA_1RC0RD_1RG0LB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5117_06 : ~halts (TM_from_str "1RB0RC_0LA1LD_1RD0LF_1LE0RA_1LC0LD_1LG0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RD_1LD0RF_1RE0LA_1RC0RD_1RG0LC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5117_07 : ~halts (TM_from_str "1RB0RC_0LA1LD_1RD0LF_1LE0RA_1LC0LD_1LG1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RD_1LD0RF_1RE0LA_1RC0RD_1RG1RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5117_08 : ~halts (TM_from_str "1RB0RC_0LA1LD_1RD0LF_1LE0RA_1LC0LD_1LG1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RD_1LD0RF_1RE0LA_1RC0RD_1RG1LB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5117_09 : ~halts (TM_from_str "1RB0RC_0LA1LD_1RD0LG_1LE0RA_1LC0LF_0LE---_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RD_1LD0RG_1RE0LA_1RC0RF_0RE---_1RF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5117_10 : ~halts (TM_from_str "1RB0RC_0LA1LD_1RD0LG_1LE0RA_1LC0LF_0LE---_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RD_1LD0RG_1RE0LA_1RC0RF_0RE---_1RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5117_11 : ~halts (TM_from_str "1RB0RC_0LA1LD_1RD0LG_1LE0RA_1LC0LF_0LE---_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RD_1LD0RG_1RE0LA_1RC0RF_0RE---_1RF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5117_12 : ~halts (TM_from_str "1RB0RC_0LA1LD_1RD0LG_1LE0RA_1LC0LF_0LE---_1LF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RD_1LD0RG_1RE0LA_1RC0RF_0RE---_1RF1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5117_13 : ~halts (TM_from_str "1RB0RC_0LA1LD_1RD0LG_1LE0RA_1LC0LF_0LE---_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RD_1LD0RG_1RE0LA_1RC0RF_0RE---_1RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5117_14 : ~halts (TM_from_str "1RB0RC_0LA1LD_1RD0RC_1LE1RA_1LF0LE_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RD_1LD0LC_1RE1LA_1RF0RE_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.
