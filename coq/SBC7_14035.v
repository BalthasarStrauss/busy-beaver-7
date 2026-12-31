(* SBC7_14035.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14035) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14035_00 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LF1RD_---0LA_0RB1RE_1RA0LA_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14035_01 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LF1RD_---0LA_0RB1RE_1RA0LA_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14035_02 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RD1LD_1RA1LA_0RB1RF_0RF1RD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14035_03 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RF1RD_1LA0LE_1LA1RC_0RB0LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14035_04 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RF1RD_1LF0LE_1LA1RC_0RB0LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14035_05 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RG1LD_1RA1LA_1RC1RF_0RF1RD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14035_06 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LA0RD_0LF1LE_0LF---_0RC1LG_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1RA0LD_0RF1RE_0RF---_0LC1RG_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14035_07 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LA1LD_1RA1LA_0RC1RF_0RF1RD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14035_08 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LA1RD_0LA1LA_1LF---_1LB0LD_0RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1RA1LD_0RA1RA_1RF---_1RB0RD_0LD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10001 d1=10011 d1a=- *)
Lemma sbc7_14035_09 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LD0LC_1LE0LA_1RF0RE_1RB1LB_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1RD0RC_1RE0RA_1LF0LE_1LB1RB_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [1;0;0;0;1] [1;0;0;1;1] [0;1;1;0;1] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14035_10 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LF1LD_1LE1LA_0LB0LD_0RB---_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1RF1RD_1RE1RA_0RB0RD_0LB---_1LB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14035_11 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RA0LD_0RB0LA_0RF1RE_0LA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14035_12 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RA1LD_0LB0LF_---1RF_0RA0LC_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1LA1RD_0RB0RF_---1LF_0LA0RC_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14035_13 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RA1LD_0LB0RD_---1RF_0RA0LC_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1LA1RD_0RB0LD_---1LF_0LA0RC_1LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14035_14 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RA1RD_0RF1RE_1LA0LD_1RC0RF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.
