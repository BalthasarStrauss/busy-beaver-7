(* SBC7_15395.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15395) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15395_00 : ~halts (TM_from_str "1RB1LC_0LA1RF_1RD0LC_0RB1RE_1LC0RD_0RE1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15395_01 : ~halts (TM_from_str "1RB1LC_0LA1RF_1RD1LB_0RE0RD_1RA1RC_---0RG_1LC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15395_02 : ~halts (TM_from_str "1RB1LC_0LA1RF_1RD1RE_---0LE_0RF1LA_1RG0RD_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15395_03 : ~halts (TM_from_str "1RB1LC_0LA1RG_0LD0LB_0RE---_1RF0LB_0RG0RD_1LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LG_0RD0RB_0LE---_1LF0RB_0LG0LD_1RG0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E B [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15395_04 : ~halts (TM_from_str "1RB1LC_0LA1RG_1LD0LD_1RE1RB_0RC1RF_0RA0RE_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15395_05 : ~halts (TM_from_str "1RB1LC_0LA1RG_1LD0LF_0RE0LD_0LB1LF_1RC0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LG_1RD0RF_0LE0RD_0RB1RF_1LC0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A D [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15395_06 : ~halts (TM_from_str "1RB1LC_0LA1RG_1LD1LE_1RC1RF_0LG0LD_---0RB_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LG_1RD1RE_1LC1LF_0RG0RD_---0LB_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_15395_07 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RC0LD_1LB0RE_1RF---_1RB1RG_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1111 d1a=- *)
Lemma sbc7_15395_08 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD0LB_0RF0RE_0RC---_1LA0LC_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LG_1LD0RB_0LF0LE_0LC---_1RA0RC_1RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1] [0] [1;0;1;0] [1;1;1;1] [1;1;1;1] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15395_09 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD0LB_1RF0RE_0RD0LF_1LC0RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15395_10 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD0LB_1RF0RE_0RD0RF_0LB0RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15395_11 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD0LF_1RA1LE_0RC1RE_1LB0RE_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15395_12 : ~halts (TM_from_str "1RB1LC_0LB1LC_1LD0LB_1RE0RB_1RG1RF_0RD0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15395_13 : ~halts (TM_from_str "1RB1LC_0LB1LC_1LD0LG_1RE0RB_0RG1RF_0RD0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15395_14 : ~halts (TM_from_str "1RB1LC_0LB1LC_1LD0LG_1RE0RB_1RB1RF_0RD0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
