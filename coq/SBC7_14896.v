(* SBC7_14896.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14896) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14896_00 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD1RG_0LA0RB_0LF0LC_1LA---_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14896_01 : ~halts (TM_from_str "1RB0RE_0RC1RF_1RD0RG_1LE0RF_1LG0LF_0LA0LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C D [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_14896_02 : ~halts (TM_from_str "1RB0RE_0RC1RG_0LD---_1LE0RD_0LF0LD_1LA0RA_1RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LG_0RD---_1RE0LD_0RF0RD_1RA0LA_1LE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A E [1] [1] [1;1;0] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14896_03 : ~halts (TM_from_str "1RB0RE_0RC1RG_0LD0RB_1RE0LE_0RF1LC_1LC1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14896_04 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD0RE_1RE0LD_0RF1RC_0LC1RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14896_05 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD0RF_1RA0RF_1LC1RB_0RE0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14896_06 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD0RF_1RA0RF_1LC1RB_0RE0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14896_07 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD1LA_1LA1LE_---0LF_0LC0LC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LG_1RD1RA_1RA1RE_---0RF_0RC0RC_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14896_08 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD1LA_1LA1LE_---0LF_0LC1RD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LG_1RD1RA_1RA1RE_---0RF_0RC1LD_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14896_09 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD1RA_0LA0RE_0LF0RB_0LB1LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14896_10 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD1RA_0LA0RF_0LF---_0LB0RB_0LG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14896_11 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD1RA_0LA0RF_0LF1LD_0LB0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14896_12 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD1RA_0LA0RG_0LF---_0LB1LD_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14896_13 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD1RA_0LA1LC_0LF0RB_0LB1LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14896_14 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD1RE_0LE1LA_0RF1LD_0LA0RB_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
