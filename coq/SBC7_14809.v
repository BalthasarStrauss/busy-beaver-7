(* SBC7_14809.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14809) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14809_00 : ~halts (TM_from_str "1RB0RE_0LC0RC_0RD1RC_1LE1RA_0LF---_1RG0LG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_14809_01 : ~halts (TM_from_str "1RB0RE_0LC0RC_0RD1RC_1LE1RA_0LF0RG_1LC1LE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14809_02 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LD0RD_1LA0RG_0LG0LF_1LC---_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LC_1RD0LD_1RA0LG_0RG0RF_1RC---_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14809_03 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LD0RD_1LA1RE_0LC0LF_1LC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LC_1RD0LD_1RA1LE_0RC0RF_1RC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14809_04 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LD1LC_0LE0LA_1LF1RA_1LG---_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LC_1RD1RC_0RE0RA_1RF1LA_1RG---_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_14809_05 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LD1LC_1RA0LF_1RG0RF_0LE0LA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LC_1RD1RC_1LA0RF_1LG0LF_0RE0RA_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A C [1] [0] [0;1;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14809_06 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LD1RC_1RA0LB_0RA0RF_0LB0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14809_07 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LD1RC_1RA0LB_0RA0RF_0LB0RG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14809_08 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LD1RC_1RA0LB_0RA0RF_0LB1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14809_09 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LD1RC_1RA0LB_0RA0RF_0LB1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14809_10 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LD1RC_1RA0LB_0RA0RF_0LF1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14809_11 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LD1RC_1RA0LB_0RA0RF_0LG0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14809_12 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LD1RC_1RA0LB_0RA0RF_1LG1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14809_13 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LD1RC_1RA0LB_0RA1RF_0LD0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14809_14 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LD1RC_1RA0LB_0RA1RF_0LD0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
