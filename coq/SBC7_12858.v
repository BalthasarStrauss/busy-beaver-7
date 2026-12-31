(* SBC7_12858.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12858) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_12858_00 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RF_1RB1LE_1RG0LC_0RE0RA_0RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12858_01 : ~halts (TM_from_str "1RB---_1RC0RB_1RD0LC_0RE1RF_0LF1RG_1LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12858_02 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0LF_1LF1LE_1LG0LD_0RF1RB_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1RD0RF_1RF1RE_1RG0RD_0LF1LB_1RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_12858_03 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RE_0LE0RB_0LF0LC_1LG1LE_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LE_0RE0LB_0RF0RC_1RG1RE_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F E [1] [0] [1;0;1] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12858_04 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0LE_0LE0LC_0RF0RA_1RG0RD_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12858_05 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0LE_0LF0LC_0RB1RG_0RB1LE_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12858_06 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0LG_0LF0LE_1LD1RE_0RB0RA_1RF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12858_07 : ~halts (TM_from_str "1RB---_1RC0RE_0LD0LG_0RF1LE_1LC0RF_1LA0RG_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_0RD0RG_0LF1RE_1RC0LF_1RA0LG_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12858_08 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0LG_1LB1RA_1RB1RF_0LC0LB_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_12858_09 : ~halts (TM_from_str "1RB---_1RC0RF_0LC1LD_1RF0LE_0LB0RD_1LE1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_0RC1RD_1LF0RE_0RB0LD_1RE1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12858_10 : ~halts (TM_from_str "1RB---_1RC0RF_0LD1RG_0LB1RE_1LF0RD_0LG0LE_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12858_11 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1LD_1RE0LF_1LD0RA_0RG1RC_0LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12858_12 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RE_0RB0LE_1LG1LA_0LD1RC_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LE_0LB0RE_1RG1RA_0RD1LC_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12858_13 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RG_0LG1RE_0RF1LE_0LG0LC_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12858_14 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RG_0RB1RE_1LF0LD_0LG0LE_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
