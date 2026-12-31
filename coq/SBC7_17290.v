(* SBC7_17290.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17290) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17290_00 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD0RA_1LE---_0LF0LB_1RB0LC_1LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD0LA_1RE---_0RF0RB_1LB0RC_1RG1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [1;0;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17290_01 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1LA_0LB1LF_0RF0RB_1RA0LC_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_17290_02 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1LA_0LE0RB_0RF1LF_0LA0LC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F E [1] [0] [0;1] [0] [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17290_03 : ~halts (TM_from_str "1RB1RG_0RC1RE_1RD---_1LE0RE_0RG0LF_0LA0LB_0LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17290_04 : ~halts (TM_from_str "1RB1RG_0RC1RF_0LD0RF_0RE0LG_1LF1LC_0LA1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LF_0RD0LF_0LE0RG_1RF1RC_0RA1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17290_05 : ~halts (TM_from_str "1RB1RG_0RC1RF_0RD---_1LE0RF_1LA0LB_0RA1LE_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat G G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17290_06 : ~halts (TM_from_str "1RB1RG_0RC1RF_0RD---_1LE0RF_1LA0RA_0RA1LE_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat G G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17290_07 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LC1RD_0RE0LD_1LF0RB_0LA0RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A E C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17290_08 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD0RA_0LE---_1LF1LE_0RC0LC_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17290_09 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD0RF_0LE0LC_0RA0LC_1RG---_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;0] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17290_10 : ~halts (TM_from_str "1RB1RG_0RC1RF_1RD---_1LE0RE_0RG0LF_0LA0LB_0LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17290_11 : ~halts (TM_from_str "1RB1RG_0RC1RF_1RD0LE_0LC1RA_1LC1RE_0RC0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17290_12 : ~halts (TM_from_str "1RB1RG_0RC1RF_1RD0LE_0LE1RA_1LC1RE_0RC0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17290_13 : ~halts (TM_from_str "1RB1RG_0RC1RF_1RD0LE_1LC1RA_1LC1RD_0RC0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17290_14 : ~halts (TM_from_str "1RB1RG_0RC1RF_1RD0LE_1LC1RA_1LC1RE_0RC0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
