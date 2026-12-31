(* SBC7_14064.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14064) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14064_00 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD0RB_1LA1RF_0LA1RD_0RG0RC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14064_01 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD0RB_1LA1RF_0LA1RD_0RG0RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14064_02 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD0RB_1LA1RF_0LA1RD_1RG0RC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14064_03 : ~halts (TM_from_str "1RB0LE_1RC0LG_0LC0RD_1RE---_1LF0LG_0RB1LG_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RG_0RC0LD_1LE---_1RF0RG_0LB1RG_1RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14064_04 : ~halts (TM_from_str "1RB0LE_1RC0LG_0LD---_0LF0RE_1RF1RD_1LG0RA_1RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RG_0RD---_0RF0LE_1LF1LD_1RG0LA_1LD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G F [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14064_05 : ~halts (TM_from_str "1RB0LE_1RC0LG_0LD---_0RF1RE_1LA0LD_1RG0RC_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14064_06 : ~halts (TM_from_str "1RB0LE_1RC0LG_0LD---_0RF1RE_1LA0LD_1RG0RF_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14064_07 : ~halts (TM_from_str "1RB0LE_1RC0LG_0RD0LA_1LE0RE_0LF1LG_1RC1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RG_0LD0RA_1RE0LE_0RF1RG_1LC1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_14064_08 : ~halts (TM_from_str "1RB0LE_1RC0LG_0RD0RB_1LE0RE_0RF1LA_0LA1LF_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F C [1] [0] [0;1;0] [0] [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14064_09 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD---_0LD0RA_1LF1RD_1LA0LF_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RG_1RD---_0RD0LA_1RF1LD_1RA0RF_0LE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14064_10 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD0RA_0RB0LE_1LD0LF_1LA---_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14064_11 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD0RA_1RF0LA_1LD1LG_1LG1RD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14064_12 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD0RA_1RF0LA_1LD1LG_1RC1RD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_14064_13 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD0RA_1RF0LA_1LD1RC_0RB1RF_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14064_14 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD0RA_1RF0LA_1LD1RE_0RB1RF_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
