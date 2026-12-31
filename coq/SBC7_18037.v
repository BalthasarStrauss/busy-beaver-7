(* SBC7_18037.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18037) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18037_00 : ~halts (TM_from_str "1RB0LE_1LC---_1RF0LD_1LE1RG_1LC0LB_1LA0RD_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_1LF0RD_1RE1LG_1RC0RB_1RA0LD_0RG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18037_01 : ~halts (TM_from_str "1RB0LE_1LC---_1RF1LD_1RA1RG_1RD0RF_0LB0RE_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18037_02 : ~halts (TM_from_str "1RB0LE_1LC---_1RF1LD_1RC0LE_1LC1RG_1RE0RF_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18037_03 : ~halts (TM_from_str "1RB0LE_1LC0LA_0RB1LD_1LE0RD_1RF1LG_1RD1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RA_0LB1RD_1RE0LD_1LF1RG_1LD1RA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18037_04 : ~halts (TM_from_str "1RB0LE_1LC0LD_1RE0LD_1LC1RF_0RD0RA_1RG---_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=0111 *)
Lemma sbc7_18037_05 : ~halts (TM_from_str "1RB0LE_1LC0LF_1RE1LD_1LB0RF_0RA0RD_0LC0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RF_1LE1RD_1RB0LF_0LA0LD_0RC0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] [0;1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18037_06 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RA1LD_1LE0LB_1RC0LF_1LE0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LA1RD_1RE0RB_1LC0RF_1RE0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18037_07 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RD1RC_1LD1LA_0LB0LF_1LE1LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LD1LC_1RD1RA_0RB0RF_1RE1RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18037_08 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RD1RC_1LD1LA_0LB0LF_1LE1LG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LD1LC_1RD1RA_0RB0RF_1RE1RG_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18037_09 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LA1RD_0LB1RC_0LC0LF_1LE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_1RA1LD_0RB1LC_0RC0RF_1RE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18037_10 : ~halts (TM_from_str "1RB0LE_1LC0RB_0RC1RD_1LA0RB_1LF0RA_1LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LB_0LC1LD_1RA0LB_1RF0LA_1RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18037_11 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RF1LD_1LE0RB_0LC1RG_0LB0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LB_1LF1RD_1RE0LB_0RC1LG_0RB0LD_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18037_12 : ~halts (TM_from_str "1RB0LE_1LC0RC_0LE1RD_0RB0LA_1RD1LF_0LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0RE1LD_0LB0RA_1LD1RF_0RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18037_13 : ~halts (TM_from_str "1RB0LE_1LC0RC_0LF1RD_0LG0LA_0LF---_1RG1LB_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0RF1LD_0RG0RA_0RF---_1LG1RB_0LB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18037_14 : ~halts (TM_from_str "1RB0LE_1LC0RC_0LG1RD_0RB0LA_0LF---_0RD1LB_1RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0RG1LD_0LB0RA_0RF---_0LD1RB_1LD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
