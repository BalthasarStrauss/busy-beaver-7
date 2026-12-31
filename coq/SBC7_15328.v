(* SBC7_15328.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15328) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15328_00 : ~halts (TM_from_str "1RB1LB_0LC0LD_1LA0LC_0RE1RD_1RF---_1RG0LG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RD_1RA0RC_0LE1LD_1LF---_1LG0RG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15328_01 : ~halts (TM_from_str "1RB1LB_0LC0LD_1LG0RD_0RE1LF_1LA0RC_1RE0LF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RD_1RG0LD_0LE1RF_1RA0LC_1LE0RF_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15328_02 : ~halts (TM_from_str "1RB1LB_0LC0LD_1RE1LD_0RA0LD_0RF0RG_1LD1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_15328_03 : ~halts (TM_from_str "1RB1LB_0LC0LE_1LF0RD_1LA0RA_0LA0RF_1RD1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RE_1RF0LD_1RA0LA_0RA0LF_1LD1RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A F A [0] [1] [1;0;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_15328_04 : ~halts (TM_from_str "1RB1LB_0LC0LF_0RE1RD_0RB0RG_1RF0RE_1LA1RD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E D [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15328_05 : ~halts (TM_from_str "1RB1LB_0LC0LF_1LE0RD_1RE---_0LA1RF_0RG0RC_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15328_06 : ~halts (TM_from_str "1RB1LB_0LC0LG_1LD0RC_0RE---_0RF1RE_1LF1LB_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RG_1RD0LC_0LE---_0LF1LE_1RF1RB_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E B A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15328_07 : ~halts (TM_from_str "1RB1LB_0LC0LG_1LE0RD_1RC1LD_0LA1LF_1LB---_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RG_1RE0LD_1LC1RD_0RA1RF_1RB---_1LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15328_08 : ~halts (TM_from_str "1RB1LB_0LC0LG_1LE0RD_1RC1LD_0RC1LF_1LB---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RG_1RE0LD_1LC1RD_0LC1RF_1RB---_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15328_09 : ~halts (TM_from_str "1RB1LB_0LC0LG_1RD0RC_0RE1LB_1LF0LA_0LA0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RG_1LD0LC_0LE1RB_1RF0RA_0RA0LF_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15328_10 : ~halts (TM_from_str "1RB1LB_0LC0LG_1RE1RD_0LA---_0RF0RE_1LB1RC_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15328_11 : ~halts (TM_from_str "1RB1LB_0LC0LG_1RE1RD_0LA---_0RF0RE_1LG1RC_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15328_12 : ~halts (TM_from_str "1RB1LB_0LC0LG_1RF0RD_0LE---_1LB1RC_0RE0RF_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15328_13 : ~halts (TM_from_str "1RB1LB_0LC0LG_1RF1LD_1LE0RE_0LC1RF_0RD1RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RG_1LF1RD_1RE0LE_0RC1LF_0LD1LA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15328_14 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_0RE---_1LB0RG_1LA0LC_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_0LE---_1RB0LG_1RA0RC_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.
