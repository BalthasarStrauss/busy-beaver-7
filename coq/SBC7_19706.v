(* SBC7_19706.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19706) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19706_00 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RA_0LA1LA_0LA1RG_---0RG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19706_01 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RA_0LA1LD_0LA1RG_---0RG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19706_02 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RA_0LA1LD_0RD1RG_---0RG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19706_03 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RG_1LE0RB_0LA1LA_1LE0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19706_04 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RG_1RE0RB_0LA1LA_1LE0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19706_05 : ~halts (TM_from_str "1RB1LE_0RC0LG_0LD0RA_1LA1LF_0LF0RA_1RC0LB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_0RD0LA_1RA1RF_0RF0LA_1LC0RB_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19706_06 : ~halts (TM_from_str "1RB1LE_0RC0LG_0LD0RE_0LA0RB_1LD1RF_0RE1LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_0RD0LE_0RA0LB_1RD1LF_0LE1RC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19706_07 : ~halts (TM_from_str "1RB1LE_0RC0LG_0LD0RE_0LA1RB_1LD1RF_0RE1LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_0RD0LE_0RA1LB_1RD1LF_0LE1RC_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19706_08 : ~halts (TM_from_str "1RB1LE_0RC0LG_0LD0RE_1RE---_1LF1RB_0LB0LA_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_0RD0LE_1LE---_1RF1LB_0RB0RA_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19706_09 : ~halts (TM_from_str "1RB1LE_0RC0LG_0LD0RF_0RE---_1LF0LB_0LA1RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_0RD0LF_0LE---_1RF0RB_0RA1LB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19706_10 : ~halts (TM_from_str "1RB1LE_0RC0LG_0LD0RF_0RE0LF_1LF0LB_0LA1RB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_0RD0LF_0LE0RF_1RF0RB_0RA1LB_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19706_11 : ~halts (TM_from_str "1RB1LE_0RC0LG_0RD0RG_1LE0RF_1LF---_0LA0RB_0LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G F [1] [0] [1;0;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_19706_12 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LC0RD_0RG0LE_0LF0RG_1LG---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RC0LD_0LG0RE_0RF0LG_1RG---_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F G [0] [0] [0;1;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19706_13 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LC1RD_0RF0LA_0LA0LB_0RA0RB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19706_14 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0LF_0LA1RB_1LD0LF_0RG---_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0RF_0RA1LB_1RD0RF_0LG---_0LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
