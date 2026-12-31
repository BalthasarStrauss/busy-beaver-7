(* SBC7_9525.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9525) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9525_00 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LA0LD_0RE---_0LF0RG_0LC0RA_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RA0RD_0LE---_0RF0LG_0RC0LA_1LE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9525_01 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LA1LD_0RE---_0LF0LF_0LC0RA_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RA1RD_0LE---_0RF0RF_0RC0LA_1LE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=111 *)
Lemma sbc7_9525_02 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LA1RD_---0RB_0LF0LC_1LA0LC_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RA1LD_---0LB_0RF0RC_1RA0RC_1RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=111 *)
Lemma sbc7_9525_03 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LA1RD_---0RB_0LF0LC_1LA0LF_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RA1LD_---0LB_0RF0RC_1RA0RF_1RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_9525_04 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LA1RD_---0RB_1LF0LC_0LA0LF_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RA1LD_---0LB_1RF0RC_0RA0RF_1RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_9525_05 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LA1RD_---0RB_1LF0RG_0LA0LC_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RA1LD_---0LB_1RF0LG_0RA0RC_0RG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_9525_06 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LA1RD_---0RB_1LF0RG_0LB0LC_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RA1LD_---0LB_1RF0LG_0RB0RC_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_9525_07 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LA1RD_---0RB_1LF1LB_0LB0LC_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RA1LD_---0LB_1RF1RB_0RB0RC_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_9525_08 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LA1RD_0RB0LC_1LF1LD_0LA0LF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RA1LD_0LB0RC_1RF1RD_0RA0RF_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_9525_09 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LA1RD_0RE0RB_1LF0LD_0LA0LF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RA1LD_0LE0LB_1RF0RD_0RA0RF_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9525_10 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LD0LC_1RA0LC_---1RF_0LD0RA_0RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9525_11 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LD0LC_1RA0LC_---1RF_0LD0RA_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9525_12 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LD0LC_1RE0LC_---0RF_1RB0RA_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9525_13 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RA_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LA_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9525_14 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RA_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LA_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
