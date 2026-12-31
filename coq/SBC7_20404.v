(* SBC7_20404.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20404) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20404_00 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LD0LC_1LA1LF_0RA0RA_0LE0LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LE_0RD0RC_1RA1RF_0LA0LA_0RE0RB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_20404_01 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LD0LC_1LA1LF_0RA0RE_0LE0LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LE_0RD0RC_1RA1RF_0LA0LE_0RE0RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D C [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_20404_02 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LE1RD_---0RE_1RF0LG_0LA0RC_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_20404_03 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RD0LB_0LA1RA_0LF0RF_1RB0RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_20404_04 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RD0LB_0LA1RA_0LF0RF_1RB0RD_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_20404_05 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RD0LB_0LA1RA_1LC0RF_1RB0RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_20404_06 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RD0LB_0LA1RA_1LC0RF_1RB0RD_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_20404_07 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RD0LB_0LF1RA_1LC0RF_1RB0RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_20404_08 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RD0LB_0LF1RA_1LC0RF_1RB0RD_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20404_09 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RD0LB_1RA0RA_0RF0RA_0RD1LG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_20404_10 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RD1LD_0LB0RA_1LF1RC_---1LE_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B D [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20404_11 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RE0LD_1LC0RF_1LD0RA_0LA0RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_20404_12 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RF0LD_0RA0LF_1RB---_0LG0LB_1RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D G [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20404_13 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RF0LD_1LA1LC_0RF0LD_1RB1RA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20404_14 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RF0LD_1LA1LC_0RF1LA_1RB1RA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
