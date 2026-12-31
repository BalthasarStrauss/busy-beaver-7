(* SBC7_15738.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15738) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15738_00 : ~halts (TM_from_str "1RB1LD_0RC1LB_1LD1RE_0LA1RB_1RB0RF_0LD0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_15738_01 : ~halts (TM_from_str "1RB1LD_0RC1LB_1LD1RE_0LA1RB_1RF0LA_0LD0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15738_02 : ~halts (TM_from_str "1RB1LD_0RC1LB_1LD1RE_0LA1RB_1RF0LA_0RC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15738_03 : ~halts (TM_from_str "1RB1LD_0RC1LB_1LD1RE_0LA1RE_1RB0RF_0LD0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15738_04 : ~halts (TM_from_str "1RB1LD_0RC1LB_1LD1RF_0LE0RG_1LB0RB_1RD0LA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15738_05 : ~halts (TM_from_str "1RB1LD_0RC1LB_1LD1RF_0LE1RG_1LB0RB_1RD0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15738_06 : ~halts (TM_from_str "1RB1LD_0RC1LB_1RD0RG_1LE1LB_0LF1LF_0LA0LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_1LD0LG_1RE1RB_0RF1RF_0RA0RE_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15738_07 : ~halts (TM_from_str "1RB1LD_0RC1LB_1RD0RG_1LE1RB_0LF1LF_0LA0LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_1LD0LG_1RE1LB_0RF1RF_0RA0RE_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15738_08 : ~halts (TM_from_str "1RB1LD_0RC1LB_1RD1RA_0LA1RE_1RG0RF_0LD0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15738_09 : ~halts (TM_from_str "1RB1LD_0RC1LB_1RD1RA_0LA1RE_1RG0RF_0LD0RB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15738_10 : ~halts (TM_from_str "1RB1LD_0RC1LC_0LD1LE_1LE---_1RF0LF_1LA0RG_1RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RC_0RD1RE_1RE---_1LF0RF_1RA0LG_1LF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15738_11 : ~halts (TM_from_str "1RB1LD_0RC1LC_0LD1LG_1LE---_1RF0LF_1LA0RG_1RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RC_0RD1RG_1RE---_1LF0RF_1RA0LG_1LF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G A E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15738_12 : ~halts (TM_from_str "1RB1LD_0RC1LC_0RD0LB_1LE0RG_0LF---_0LA0LE_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RC_0LD0RB_1RE0LG_0RF---_0RA0RE_0RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15738_13 : ~halts (TM_from_str "1RB1LD_0RC1LC_0RD0LB_1LE1LG_0LF0RA_0LA0LE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RC_0LD0RB_1RE1RG_0RF0LA_0RA0RE_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15738_14 : ~halts (TM_from_str "1RB1LD_0RC1LC_0RD0LB_1LE1RB_1LF---_0LA1RG_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RC_0LD0RB_1RE1LB_1RF---_0RA1LG_0RF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.
