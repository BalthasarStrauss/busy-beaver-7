(* SBC7_6103.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6103) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010010 d1=110010 d1a=1 *)
Lemma sbc7_6103_00 : ~halts (TM_from_str "1RB0RF_0LC---_0RD1LD_1LE0RA_1RD0LG_1RC0LA_1LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;0] [1;1;0;0;1;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6103_01 : ~halts (TM_from_str "1RB0RF_0LC---_0RD1LD_1LE0RG_1RA0RG_1LB1RC_0RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_6103_02 : ~halts (TM_from_str "1RB0RF_0LC---_0RG0LD_1LE0RE_1RA1LF_0LC1RC_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0LG0RD_1RE0LE_1LA1RF_0RC1LC_1RD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_6103_03 : ~halts (TM_from_str "1RB0RF_0LC---_0RG0RD_0LE0RC_1LF0RE_1RD1LC_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_6103_04 : ~halts (TM_from_str "1RB0RF_0LC---_1LD0RB_1LE0LD_1RA0LF_1LD1RG_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1RD0LB_1RE0RD_1LA0RF_1RD1LG_0RG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_6103_05 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1LC_1RE0LA_1RG0RA_1RE0LD_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1RD1RC_1LE0RA_1LG0LA_1LE0RD_1RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_6103_06 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1LC_1RE0LA_1RG0RA_1RE0LF_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1RD1RC_1LE0RA_1LG0LA_1LE0RF_1RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_6103_07 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1RC_0LD0RE_1RA0LF_1LG1RD_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1RD1LC_0RD0LE_1LA0RF_1RG1LD_1RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6103_08 : ~halts (TM_from_str "1RB0RF_0LC---_1LE0LD_1LB0RF_1RA0LC_1RG0LD_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6103_09 : ~halts (TM_from_str "1RB0RF_0LC---_1LE0RD_1RC0RG_1LF1LC_0LA0LB_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1RE0LD_1LC0LG_1RF1RC_0RA0RB_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_6103_10 : ~halts (TM_from_str "1RB0RF_0LC---_1LF0LD_1RE0LB_1RC0RF_1RE1LG_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1RF0RD_1LE0RB_1LC0LF_1LE1RG_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6103_11 : ~halts (TM_from_str "1RB0RF_0LC---_1LF1RD_1RE0LG_0RC1LA_0LD0RE_0RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6103_12 : ~halts (TM_from_str "1RB0RF_0LC---_1LF1RD_1RE0LG_0RC1LA_0LD0RE_0RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6103_13 : ~halts (TM_from_str "1RB0RF_0LC---_1LG0LD_0LE0RA_1RF1LB_0RG1LD_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1RG0RD_0RE0LA_1LF1RB_0LG1RD_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_6103_14 : ~halts (TM_from_str "1RB0RF_0LC---_1RA1LD_0LE0LE_1LC1RG_1RE0RF_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.
