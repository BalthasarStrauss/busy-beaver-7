(* SBC7_12656.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12656) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12656_00 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB1LE_0LF0LA_0LD0RE_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB1RE_0RF0RA_0RD0LE_0LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12656_01 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB1RA_0LF0LC_0LB0RE_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB1LA_0RF0RC_0RB0LE_0LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12656_02 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1RC1LB_0LF0LA_0LD0LB_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1LC1RB_0RF0RA_0RD0RB_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12656_03 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_1LB---_0LF0LA_0RG0LB_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LF_1RB---_0RF0RA_0LG0RB_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101011 d1=011011 d1a=1 *)
Lemma sbc7_12656_04 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_1LB0RE_0LC1LF_0LD0RG_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LF_1RB0LE_0RC1RF_0RD0LG_0LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G B D [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_12656_05 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RG_0RB0RD_0LF0RD_0LG0RE_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=110010 d1a=11 *)
Lemma sbc7_12656_06 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RG_0RB0RD_0LF1LD_0LG0RE_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [1;0;0] [0] [0;0;0;0;1;0] [1;1;0;0;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12656_07 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0RD_0LB1RE_0LF0RF_1LD0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12656_08 : ~halts (TM_from_str "1RB---_0RC1LF_0LD0LA_1LE0RE_1RG0LF_0LD0RE_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0RD0RA_1RE0LE_1LG0RF_0RD0LE_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12656_09 : ~halts (TM_from_str "1RB---_0RC1LF_0LD1RG_1LE0LB_1RB1LF_0LG0LA_0RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0RD1LG_1RE0RB_1LB1RF_0RG0RA_0LE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12656_10 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RD_0LE0RA_1LA1LF_0LG1RF_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0LD_0RE0LA_1RA1RF_0RG1LF_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12656_11 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RF_0LE0LD_1LB1LC_0LA0RG_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0LF_0RE0RD_1RB1RC_0RA0LG_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12656_12 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RF_0LE0LG_1LB1LC_0LA0RG_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0LF_0RE0RG_1RB1RC_0RA0LG_0RE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12656_13 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RG_0LE0LB_0RF1LC_0LA0LC_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0LG_0RE0RB_0LF1RC_0RA0RC_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12656_14 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1LA_0LE1RG_0RF1LC_0LA0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1RA_0RE1LG_0LF1RC_0RA0LF_0RG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
