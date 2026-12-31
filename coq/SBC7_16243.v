(* SBC7_16243.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16243) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16243_00 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD1RF_0LA0RB_0LF1RG_0RD1RD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16243_01 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD1RF_0LA0RG_0LA1RF_0RD0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16243_02 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD1RF_0LA0RG_0LF1LB_0RD0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16243_03 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD1RF_0LA0RG_0LF1RF_0RD0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16243_04 : ~halts (TM_from_str "1RB1LE_0RC1RE_1RD0LA_1LE1RG_0RB0LF_1LC---_0LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16243_05 : ~halts (TM_from_str "1RB1LE_0RC1RE_1RD1RF_0LA1LA_0LF---_0RG0LB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16243_06 : ~halts (TM_from_str "1RB1LE_0RC1RF_0LD0LC_1LA---_0LF1LG_0RA0RB_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16243_07 : ~halts (TM_from_str "1RB1LE_0RC1RF_0LD0LG_0LA0LE_0RB1LC_0RG1RC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_0RD0RG_0RA0RE_0LB1RC_0LG1LC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16243_08 : ~halts (TM_from_str "1RB1LE_0RC1RF_0LD0LG_1LE0LB_1RF1LC_0LF0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_0RD0RG_1RE0RB_1LF1RC_0RF0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16243_09 : ~halts (TM_from_str "1RB1LE_0RC1RF_0LD1RB_0RE---_1LF0LG_0LA1RC_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_0RD1LB_0LE---_1RF0RG_0RA1LC_0LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_16243_10 : ~halts (TM_from_str "1RB1LE_0RC1RF_0LD1RG_1LA0RC_1LC0RD_0RE---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_0RD1LG_1RA0LC_1RC0LD_0LE---_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D C [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16243_11 : ~halts (TM_from_str "1RB1LE_0RC1RF_0RD0RB_1LE1RA_0LF1LG_0LA0RE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16243_12 : ~halts (TM_from_str "1RB1LE_0RC1RF_0RD0RB_1LE1RA_0LF1RG_0LA0LB_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16243_13 : ~halts (TM_from_str "1RB1LE_0RC1RF_0RD0RB_1LE1RA_0LF1RG_0LA0LB_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16243_14 : ~halts (TM_from_str "1RB1LE_0RC1RF_0RD0RG_1LE1RA_0LF1RE_0LA0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
