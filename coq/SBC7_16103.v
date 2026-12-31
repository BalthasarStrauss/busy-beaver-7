(* SBC7_16103.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16103) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_16103_00 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RF_0LA0RA_1LD1LG_0RG0LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD1LF_0RA0LA_1RD1RG_0LG0RE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_16103_01 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RF_0LA1LD_1LD0LG_0RA0LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD1LF_0RA1RD_1RD0RG_0LA0RE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16103_02 : ~halts (TM_from_str "1RB1LE_0RC0LG_0LD0RA_1LA1LF_0LF1LB_1RC0LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_0RD0LA_1RA1RF_0RF1RB_1LC0RD_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16103_03 : ~halts (TM_from_str "1RB1LE_0RC0LG_0LD0RA_1LA1LF_0LF1RB_1RC0LB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_0RD0LA_1RA1RF_0RF1LB_1LC0RB_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16103_04 : ~halts (TM_from_str "1RB1LE_0RC0LG_0LD0RF_0RE0LF_1LF1LB_0LA1RB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_0RD0LF_0LE0RF_1RF1RB_0RA1LB_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16103_05 : ~halts (TM_from_str "1RB1LE_0RC0LG_0LD0RF_0RE0RB_1LD1LF_0LA1LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_0RD0LF_0LE0LB_1RD1RF_0RA1RB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16103_06 : ~halts (TM_from_str "1RB1LE_0RC0LG_0LD0RF_0RE1RB_1LD1LF_0LA1LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_0RD0LF_0LE1LB_1RD1RF_0RA1RB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16103_07 : ~halts (TM_from_str "1RB1LE_0RC0LG_0LD0RF_1RC0RE_1LF1LB_0LA1RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_0RD0LF_1LC0LE_1RF1RB_0RA1LB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16103_08 : ~halts (TM_from_str "1RB1LE_0RC0LG_0LD1LD_0RE0LB_1LF0RF_0LA1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_0RD1RD_0LE0RB_1RF0LF_0RA1LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16103_09 : ~halts (TM_from_str "1RB1LE_0RC0LG_0LD1RF_0LE---_0LA0RF_0RG0RD_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16103_10 : ~halts (TM_from_str "1RB1LE_0RC0LG_0LD1RG_1LE0RB_0LA1RF_---0RD_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A D C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16103_11 : ~halts (TM_from_str "1RB1LE_0RC0LG_0RD0RB_1LE1RA_0LF1RE_0LA0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16103_12 : ~halts (TM_from_str "1RB1LE_0RC0LG_0RD0RB_1LE1RA_0LF1RE_0LA1LC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16103_13 : ~halts (TM_from_str "1RB1LE_0RC0LG_0RD0RB_1LE1RA_0LF1RF_1RA0LA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=01011 d1=01111 d1a=011 *)
Lemma sbc7_16103_14 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LB1LD_0LA0LC_1RF1LD_1LC0RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RB1RD_0RA0RC_1LF1RD_1RC0LA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E A [0] [1] [1] [1] [0;1;0;1;1] [0;1;1;1;1] [1;1;1;0;0] [0;1;1] [0;1;0;1;1] 15000%N. Qed.
