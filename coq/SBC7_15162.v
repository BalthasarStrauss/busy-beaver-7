(* SBC7_15162.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15162) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15162_00 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD0LF_---0RE_1RC1RA_0LA0RC_1LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1LD0RF_---0LE_1LC1LA_0RA0LC_1RF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15162_01 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD0LF_0LA0RE_---1RA_0LA0RC_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1LD0RF_0RA0LE_---1LA_0RA0LC_1RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15162_02 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD0LF_0LE0RE_---1RA_0LA0RC_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1LD0RF_0RE0LE_---1LA_0RA0LC_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15162_03 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD0LF_0LF0RE_---1RA_0LA0RC_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1LD0RF_0RF0LE_---1LA_0RA0LC_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15162_04 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD0LF_0RB0RE_---1RA_0LA0RD_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1LD0RF_0LB0LE_---1LA_0RA0LD_1RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15162_05 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD0LF_0RC0RE_---1RA_0LA0RC_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1LD0RF_0LC0LE_---1LA_0RA0LC_1RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15162_06 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD0LF_1LA0RE_---1RA_0LA0LC_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1LD0RF_1RA0LE_---1LA_0RA0RC_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15162_07 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD0LF_1LA0RE_---1RA_0LA1RD_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1LD0RF_1RA0LE_---1LA_0RA1LD_1RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15162_08 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD0LF_1LA0RE_---1RA_0LA1RD_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1LD0RF_1RA0LE_---1LA_0RA1LD_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15162_09 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD0LF_1RA0RE_---1RA_0LA0RC_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1LD0RF_1LA0LE_---1LA_0RA0LC_1RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15162_10 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD0LF_1RB0RE_---1RA_0LA0RC_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1LD0RF_1LB0LE_---1LA_0RA0LC_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15162_11 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD0LF_1RC0RE_---1RA_0LA0RC_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1LD0RF_1LC0LE_---1LA_0RA0LC_1RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15162_12 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD0LF_1RD0RE_---1RA_0LA0RD_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1LD0RF_1LD0LE_---1LA_0RA0LD_1RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_15162_13 : ~halts (TM_from_str "1RB0RG_1LB1RC_0RF1LD_0LA1RE_0LC0RB_1LD1RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C A [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15162_14 : ~halts (TM_from_str "1RB0RG_1LB1RC_1LF1RD_0LE0RA_1RC0LE_1LE1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.
