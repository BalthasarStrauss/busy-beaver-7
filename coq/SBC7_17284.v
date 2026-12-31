(* SBC7_17284.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17284) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17284_00 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD1RA_1RE0LD_1LF0RG_---0LA_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17284_01 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD1RB_0RE0LF_1LF0RC_0LA---_0LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RE_0RD1LB_0LE0RF_1RF0LC_0RA---_0RG1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17284_02 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD1RE_1LC---_1LF0LB_1RA0RB_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17284_03 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD1RF_1LE0RA_1RD0LA_0RG---_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17284_04 : ~halts (TM_from_str "1RB1RG_0RC1LE_0RD0RB_1LA1RA_---0LF_0LA1LA_0LF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_17284_05 : ~halts (TM_from_str "1RB1RG_0RC1LE_0RD0RB_1LA1RA_---0LF_0LA1LA_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A B [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17284_06 : ~halts (TM_from_str "1RB1RG_0RC1LE_0RD0RB_1LE1RA_0LF1RE_0LA0RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17284_07 : ~halts (TM_from_str "1RB1RG_0RC1LE_0RD0RB_1LE1RA_0LF1RF_0LA0LB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17284_08 : ~halts (TM_from_str "1RB1RG_0RC1LE_0RD0RB_1LE1RA_0LF1RF_0LA0LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17284_09 : ~halts (TM_from_str "1RB1RG_0RC1LE_0RD0RB_1LE1RA_0LF1RF_0LA0LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17284_10 : ~halts (TM_from_str "1RB1RG_0RC1LE_0RD0RB_1LE1RA_0LF1RF_0LA0RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17284_11 : ~halts (TM_from_str "1RB1RG_0RC1LE_0RD0RB_1LE1RA_0LF1RF_1RE0LA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17284_12 : ~halts (TM_from_str "1RB1RG_0RC1LE_1LD0RA_1RD0LB_1RA0LF_1LC0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17284_13 : ~halts (TM_from_str "1RB1RG_0RC1LE_1LD1RA_0RB0RB_0LF0RD_1RB0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17284_14 : ~halts (TM_from_str "1RB1RG_0RC1LE_1LD1RF_0RB0RB_0LF0RA_1RB0LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
