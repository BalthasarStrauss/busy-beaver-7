(* SBC7_13481.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13481) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_13481_00 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD0LD_1LE---_1LF0LA_1LB1RE_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0RD0RD_1RE---_1RF0RA_1RB1LE_1LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B C A [1] [0] [1] [0] [0;1;0;0] [1;1;0;0] [1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10010 d1=00010 d1a=- *)
Lemma sbc7_13481_01 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD0RF_0LE---_1LF0LF_0RG0LA_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G B [0] [0] [1] [0] [1;0;0;1;0] [0;0;0;1;0] [1;1;0;0;0] (@nil Sym) [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10010 d1=00010 d1a=- *)
Lemma sbc7_13481_02 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD0RF_0LE---_1LF0RA_0RG0LA_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G B [0] [0] [1] [0] [1;0;0;1;0] [0;0;0;1;0] [1;1;0;0;0] (@nil Sym) [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13481_03 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD0RG_0RE0LF_1LF1RG_1LA---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0RD0LG_0LE0RF_1RF1LG_1RA---_1RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13481_04 : ~halts (TM_from_str "1RB0LC_1LA0RG_0RD---_0LE0RG_0LF0RA_1LG0LC_1RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0LD---_0RE0LG_0RF0LA_1RG0RC_1LD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13481_05 : ~halts (TM_from_str "1RB0LC_1LA0RG_0RD---_1LE0LE_1LF1LF_0LB0LD_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0LD---_1RE0RE_1RF1RF_0RB0RD_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13481_06 : ~halts (TM_from_str "1RB0LC_1LA0RG_0RD---_1LE0LE_1LF1LF_0LB0LD_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0LD---_1RE0RE_1RF1RF_0RB0RD_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13481_07 : ~halts (TM_from_str "1RB0LC_1LA0RG_0RD0LE_1LE---_1RF1LB_0LA1RA_0RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0LD0RE_1RE---_1LF1RB_0RA1LA_0LF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C A [1] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_13481_08 : ~halts (TM_from_str "1RB0LC_1LA0RG_0RD1LC_1RE0LB_0LG1RF_0RB---_0LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_13481_09 : ~halts (TM_from_str "1RB0LC_1LA0RG_0RD1LC_1RE0LB_1RB1RF_0RB---_0LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13481_10 : ~halts (TM_from_str "1RB0LC_1LA0RG_0RD1LE_1LE1RF_0LF0RB_1RC0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13481_11 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD0LB_1RE1LD_0LF1RF_0RA0RE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13481_12 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD0RB_1RE0LC_0LC0RF_1RB---_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13481_13 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD0RE_1LE0LB_1LF0RE_1LA---_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD0LE_1RE0RB_1RF0LE_1RA---_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13481_14 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD0RF_1LE0LB_0RC---_1LB0RF_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD0LF_1RE0RB_0LC---_1RB0LF_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
