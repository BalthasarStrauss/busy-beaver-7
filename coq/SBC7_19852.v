(* SBC7_19852.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19852) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19852_00 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RE_0LC0RF_1LC0RG_1LG1LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1LD0LE_0RC0LF_1RC0LG_1RG1RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1000 d1a=- *)
Lemma sbc7_19852_01 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RE_0RE0LG_1RF0RG_1LG1LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1LD0LE_0LE0RG_1LF0LG_1RG1RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G A [0] [1] [1;0] [1] [1;0;0;1] [1;0;0;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19852_02 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RF_0LD0LE_0LA0LB_1LE1RG_0RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1LD0LF_0RD0RE_0RA0RB_1RE1LG_0LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F B [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19852_03 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RG_0LE0LG_1LG1LF_1LD1LB_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1LD0LG_0RE0RG_1RG1RF_1RD1RB_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19852_04 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RG_0LE0LG_1LG1LF_1LD1LB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1LD0LG_0RE0RG_1RG1RF_1RD1RB_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_19852_05 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RG_1LE0LF_0LA0LE_1LE1LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1LD0LG_1RE0RF_0RA0RE_1RE1RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19852_06 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RG_1RE1RA_0LA0LG_0LE0LE_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19852_07 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RG_1RE1RA_0LA0LG_0LE0LE_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19852_08 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RG_1RE1RA_0LA0LG_0LE0RA_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19852_09 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1LE_0RE1RA_1LF0RF_0LC0LG_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1LD1RE_0LE1LA_1RF0LF_0RC0RG_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=01 *)
Lemma sbc7_19852_10 : ~halts (TM_from_str "1RB1LF_0RC0LA_0LD0LE_1RE0LG_0RF---_1LG1RD_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RA_0RD0RE_1LE0RG_0LF---_1RG1LD_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A G [1] [0] [1;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19852_11 : ~halts (TM_from_str "1RB1LF_0RC0LA_0RD0RB_0RE0LE_1LA---_0LG1LG_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C B [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19852_12 : ~halts (TM_from_str "1RB1LF_0RC0LA_1LD0LF_0LE1RB_1RB1LC_0RG---_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RA_1RD0RF_0RE1LB_1LB1RC_0LG---_0LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19852_13 : ~halts (TM_from_str "1RB1LF_0RC0LA_1LD0RB_1RD0RE_1LF1RA_0LB0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19852_14 : ~halts (TM_from_str "1RB1LF_0RC0LA_1LD0RD_0LE0LF_1RB1LC_0RG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RA_1RD0LD_0RE0RF_1LB1RC_0LG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
