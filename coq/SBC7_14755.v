(* SBC7_14755.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14755) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_14755_00 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LG_1LG1LE_0RF---_0RC1RA_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RG_1RG1RE_0LF---_0LC1LA_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_14755_01 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA1LE_0RD1RA_0LF0LG_1LC0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA1RE_0LD1LA_0RF0RG_1RC0RA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E A [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_14755_02 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA1LE_0RD1RA_0LF0LG_1LC1LF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA1RE_0LD1LA_0RF0RG_1RC1RF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14755_03 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA1LE_1LF1RA_0RF1LG_0LA0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA1RE_1RF1LA_0LF1RG_0RA0RF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14755_04 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA1LE_1LG1RA_0RF1LF_0RA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA1RE_1RG1LA_0LF1RF_0LA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14755_05 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RD0LE_1LE1RA_0LA1LF_1LG---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LD0RE_1RE1LA_0RA1RF_1RG---_1RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14755_06 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RD0LF_0LA1RE_1RG1LC_0RE1LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14755_07 : ~halts (TM_from_str "1RB0RD_1LB1RC_1LE1RD_0LE0RF_1RF0LE_1LC1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14755_08 : ~halts (TM_from_str "1RB0RD_1LC---_0LD1RA_1RE0LG_0RF0RC_0LG1RD_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14755_09 : ~halts (TM_from_str "1RB0RD_1LC---_0LD1RA_1RE0LG_0RF0RC_1LC1RD_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14755_10 : ~halts (TM_from_str "1RB0RD_1LC---_0LD1RA_1RE0LG_0RF0RC_1LC1RD_0RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14755_11 : ~halts (TM_from_str "1RB0RD_1LC---_0LE0RA_1LC1RE_1RF0LG_0RD0LC_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14755_12 : ~halts (TM_from_str "1RB0RD_1LC---_0LE0RA_1LC1RE_1RF0LG_0RD0LC_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14755_13 : ~halts (TM_from_str "1RB0RD_1LC---_0LF0RA_0LE1RF_0RB0LE_1RG1RD_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14755_14 : ~halts (TM_from_str "1RB0RD_1LC---_0LF0RA_0RE0RE_1LB1RF_1RD0LG_0RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
