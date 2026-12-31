(* SBC7_15827.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15827) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15827_00 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LA0RC_1LF0LE_1RC0LG_1RD---_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RG_1RA0LC_1RF0RE_1LC0RG_1LD---_0LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15827_01 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LA0RC_1RF0LE_1LF0LG_0LB1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RG_1RA0LC_1LF0RE_1RF0RG_0RB1RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15827_02 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LA0RC_1RF0LE_1LF0LG_1LD1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RG_1RA0LC_1LF0RE_1RF0RG_1RD1RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15827_03 : ~halts (TM_from_str "1RB1LD_1RC1LG_1RD0LD_0RE1RF_1LF1RA_0LC---_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15827_04 : ~halts (TM_from_str "1RB1LD_1RC1LG_1RD1LC_1LE1RF_0LA0LA_---0RG_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15827_05 : ~halts (TM_from_str "1RB1LD_1RC1LG_1RD1LC_1LE1RF_0LG0LA_---0RG_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C G A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15827_06 : ~halts (TM_from_str "1RB1LD_1RC1LG_1RD1LC_1LE1RF_1LB0LA_---0RG_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15827_07 : ~halts (TM_from_str "1RB1LD_1RC1LG_1RD1LC_1LE1RF_1RB0LA_---0RG_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C G A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15827_08 : ~halts (TM_from_str "1RB1LD_1RC1LG_1RD1LC_1LE1RF_1RD0LA_---0RG_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15827_09 : ~halts (TM_from_str "1RB1LD_1RC1RA_0LD1RC_1LF1RE_1LA0RC_---0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LA_0RD1LC_1RF1LE_1RA0LC_---0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_15827_10 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LA0RE_0RE1RE_0RG0LF_1LA1LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101111 d1=101011 d1a=1 *)
Lemma sbc7_15827_11 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LB1RE_0LF0RC_1LF---_1LA0LG_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A A B [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;0;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101111 d1=101011 d1a=1 *)
Lemma sbc7_15827_12 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LD1RE_0LF0RC_1LF---_1LA0LG_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A A B [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;0;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15827_13 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0LB_0RE0LA_1RG0LF_0LG---_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0RB_0LE0RA_1LG0RF_0RG---_1RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15827_14 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA1LF_1LF1LE_0LA0LG_1RF0RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA1RF_1RF1RE_0RA0RG_1LF0LB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
