(* SBC7_15622.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15622) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15622_00 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RF_1RB0RG_0RF0RB_1RD0LB_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15622_01 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RF_1RB0RG_1RA0RB_1LG0LF_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15622_02 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RF_1RB1LD_0RF0RB_1RG0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15622_03 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD1LG_0LB0LC_0LF1RE_1RB0RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD1RG_0RB0RC_0RF1LE_1LB0LF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15622_04 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD1RF_1RB0RA_1RA0RB_---0LG_0LD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15622_05 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD1RF_1RB0RA_1RA0RB_---0LG_1RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_15622_06 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0LB_1RA1RD_0RF---_1RD0LG_0LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D B [1] [1] [1;0;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15622_07 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0RF_1RB1LD_0RF0RB_1RG0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15622_08 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0RG_1RB1LD_0RF0RB_0RC0LB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_15622_09 : ~halts (TM_from_str "1RB1LC_1LA1RF_0LD---_1LE0RG_1LB1LE_1LE0RA_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_0RD---_1RE0LG_1RB1RE_1RE0LA_0LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E A [1] [1] [1;0;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_15622_10 : ~halts (TM_from_str "1RB1LC_1LA1RF_0LD0LG_0RE1LB_1RB1RD_0LA0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_0RD0RG_0LE1RB_1LB1LD_0RA0RA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_15622_11 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0RE_0LE1RG_1LA0RD_0RC---_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD0LE_0RE1LG_1RA0LD_0LC---_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15622_12 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD1RE_---0LE_0RF1LA_1RG0RD_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15622_13 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD1RE_---0LE_0RF1LA_1RG0RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15622_14 : ~halts (TM_from_str "1RB1LC_1LA1RG_0LD---_1RE1LF_1LD0LB_1LB0RA_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LG_0RD---_1LE1RF_1RD0RB_1RB0LA_1LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
