(* SBC7_270.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 270) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_270_00 : ~halts (TM_from_str "1RB---_0LC0LC_1LE0RD_1LE0RA_1RF0LB_1RG0RF_1RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_270_01 : ~halts (TM_from_str "1RB---_0LC0LC_1LF1LD_1RE0RG_0RC0RD_1LD1LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RC_1RF1RD_1LE0LG_0LC0LD_1RD1RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [1;0;1;1;0;1] [1;1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_270_02 : ~halts (TM_from_str "1RB---_0LC0LC_1RE1LD_0LB0RE_0RF0LA_0RG0RE_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=110110 d1a=- *)
Lemma sbc7_270_03 : ~halts (TM_from_str "1RB---_0LC0LC_1RF1LD_1LE1RF_1LB0LE_1RG1LG_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RC_1LF1RD_1RE1LF_1RB0RE_1LG1RG_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_270_04 : ~halts (TM_from_str "1RB---_0LC0LC_1RF1LD_1RE0LE_0RA1LB_0RG0RF_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_270_05 : ~halts (TM_from_str "1RB---_0LC0LD_0RF1LA_0RF0LE_1RC1LB_1LG0RG_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_0LF1RA_0LF0RE_1LC1RB_1RG0LG_0RE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_270_06 : ~halts (TM_from_str "1RB---_0LC0LD_1LE0LD_1RA1LC_1RF1RE_0RG1RF_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_270_07 : ~halts (TM_from_str "1RB---_0LC0LE_0LD0RD_1RE1LF_0RF0LC_1LG0LA_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_0RD0LD_1LE1RF_0LF0RC_1RG0RA_0RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_270_08 : ~halts (TM_from_str "1RB---_0LC0LF_0LG0RD_1RE0LC_0RF0RA_1LC1RE_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_0RG0LD_1LE0RC_0LF0LA_1RC1LE_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_270_09 : ~halts (TM_from_str "1RB---_0LC0LF_1LE0RD_1RC1RD_0LA0RF_1LB1LG_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1RE0LD_1LC1LD_0RA0LF_1RB1RG_1RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_270_10 : ~halts (TM_from_str "1RB---_0LC0LF_1LE0RD_1RC1RD_0RF1LF_1LB1LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1RE0LD_1LC1LD_0LF1RF_1RB1RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_270_11 : ~halts (TM_from_str "1RB---_0LC0LF_1RF1LD_1LE0RE_0LC0RG_0RD0LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1LF1RD_1RE0LE_0RC0LG_0LD0RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_270_12 : ~halts (TM_from_str "1RB---_0LC0LG_0LA0RD_1LE0RG_0RF1LA_1RD0RG_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0RA0LD_1RE0LG_0LF1RA_1LD0LG_0RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_270_13 : ~halts (TM_from_str "1RB---_0LC0LG_0LA1RD_1RE1RB_1LF0RD_1LB1LE_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0RA1LD_1LE1LB_1RF0LD_1RB1RE_0RE1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_270_14 : ~halts (TM_from_str "1RB---_0LC0LG_0LD1LB_1LE0LA_0RF1RB_1LC0RG_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0RD1RB_1RE0RA_0LF1LB_1RC0LG_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.
