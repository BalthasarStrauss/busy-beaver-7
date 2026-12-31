(* SBC7_18693.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18693) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_18693_00 : ~halts (TM_from_str "1RB0LF_0RC0RF_0RD1LG_0LE1LA_1LA0LC_1LE0RC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_0LD1RG_0RE1RA_1RA0RC_1RE0LC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18693_01 : ~halts (TM_from_str "1RB0LF_0RC0RF_0RD1RE_0RE0LA_1LA1RB_1LG---_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B C [1] [1] [0;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_18693_02 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LB0LD_1LE0LG_1RA0LC_1LE1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E E F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18693_03 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD---_1LD1RE_0LE0RA_1LG1RE_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_1RD---_1RD1LE_0RE0LA_1RG1LE_1RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18693_04 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD0RA_0LE0LC_0RF0LC_1RG---_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_18693_05 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD0RA_1LE0LG_1RD1RA_0RE0LC_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E B [1] [0] [1;0] [0] [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_18693_06 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD0RF_1LE---_0LA0LD_1LD0RG_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_1RD0LF_1RE---_0RA0RD_1RD0LG_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18693_07 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD1RA_0LE---_1LF0LF_0RC0RG_0LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18693_08 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD1RE_0LE1RA_1RB0LB_0LC0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18693_09 : ~halts (TM_from_str "1RB0LF_0RC0RF_1RD0LA_1LE0RF_1LA0LE_1LE0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_1LD0RA_1RE0LF_1RA0RE_1RE0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18693_10 : ~halts (TM_from_str "1RB0LF_0RC0RF_1RD1LE_0RE0LA_1LF1LG_0LC1RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_1LD1RE_0LE0RA_1RF1RG_0RC1LD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18693_11 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD0LB_1LE1LF_1RF1LC_0RA0RF_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18693_12 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD0LC_1LE0LF_1RF1LC_0RA0RF_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18693_13 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD0LD_1LE1RB_1RF1LC_0RA0RF_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18693_14 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD0RA_1RE1LC_0RF1LB_1LC1RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
