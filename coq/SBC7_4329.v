(* SBC7_4329.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4329) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_4329_00 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1RB_1LE1RA_0LF1RA_0LG0RB_1LC1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4329_01 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1RB_1LE1RA_0LF1RA_0LG0RB_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4329_02 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1RB_1LE1RA_0LF1RA_0LG0RB_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=100100 d1a=1001 *)
Lemma sbc7_4329_03 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1RD_1LE1RA_0LF0RE_0LA0RB_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;0;0] [0;0;1;0;0;1] [1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=100100 d1a=1001 *)
Lemma sbc7_4329_04 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1RD_1LE1RA_0LF0RE_0LA0RB_0RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;0;0] [0;0;1;0;0;1] [1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001000 d1=101000 d1a=1 *)
Lemma sbc7_4329_05 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1RE_1LE0RF_0LF1RA_0LA0RA_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0LD1LE_1RE0LF_0RF1LA_0RA0LA_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;0;0] [1;0;1;0;0;0] [0;0;1;0;0;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4329_06 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1RE_1RE1LF_0RF0LA_1LG0RG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0LD1LE_1LE1RF_0LF0RA_1RG0LG_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4329_07 : ~halts (TM_from_str "1RB0LG_0RC---_1LD---_0RE1RF_1LF1RD_0LA0LF_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD---_0LE1LF_1RF1LD_0RA0RF_1LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4329_08 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0LB_1LE0LD_0LA1RF_1RD0RG_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0RB_1RE0RD_0RA1LF_1LD0LG_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4329_09 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0LE_0RE0LG_1LF1RD_0LA0LF_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0RE_0LE0RG_1RF1LD_0RA0RF_0LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4329_10 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RA_0RE0LC_1LF1RD_0LA0LF_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LA_0LE0RC_1RF1LD_0RA0RF_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4329_11 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RA_0RE0LC_1LF1RD_0LA0LF_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LA_0LE0RC_1RF1LD_0RA0RF_1LE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4329_12 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RA_0RE0LG_1LF1RD_0LA0LF_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LA_0LE0RG_1RF1LD_0RA0RF_1LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_4329_13 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RA_0RE0RC_1LF1RD_0LA0LF_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LA_0LE0LC_1RF1LD_0RA0RF_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_4329_14 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RA_0RE0RC_1LF1RD_0LA0LF_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LA_0LE0LC_1RF1LD_0RA0RF_1RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.
