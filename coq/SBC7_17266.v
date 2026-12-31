(* SBC7_17266.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17266) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17266_00 : ~halts (TM_from_str "1RB1RG_0RC0LG_0RD0RB_1LE1RA_0LF0RB_0LA1LE_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17266_01 : ~halts (TM_from_str "1RB1RG_0RC0LG_0RD0RB_1LE1RA_0LF0RB_0LA1RD_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17266_02 : ~halts (TM_from_str "1RB1RG_0RC0LG_0RD0RB_1LE1RA_0LF0RB_0LA1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17266_03 : ~halts (TM_from_str "1RB1RG_0RC0LG_1LD0RF_0LE1LB_0RF1LC_0LA1RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RG_1RD0LF_0RE1RB_0LF1RC_0RA1LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17266_04 : ~halts (TM_from_str "1RB1RG_0RC0LG_1LD0RF_0LE1LB_1RB1LC_0LA1RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RG_1RD0LF_0RE1RB_1LB1RC_0RA1LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17266_05 : ~halts (TM_from_str "1RB1RG_0RC0LG_1LD1RA_1LE1RF_0LA0LF_0RC0RA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [0] [1] [0] [1;1;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17266_06 : ~halts (TM_from_str "1RB1RG_0RC0LG_1LD1RE_0LE---_1RF0LB_0LA0RG_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17266_07 : ~halts (TM_from_str "1RB1RG_0RC0LG_1LD1RE_0LE---_1RF0LB_0RA1LC_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C F [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_17266_08 : ~halts (TM_from_str "1RB1RG_0RC0LG_1LD1RE_0LE---_1RF0LB_0RA1RB_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B E [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17266_09 : ~halts (TM_from_str "1RB1RG_0RC0LG_1LD1RE_0LE---_1RF0LB_0RA1RD_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C F [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_17266_10 : ~halts (TM_from_str "1RB1RG_0RC0LG_1LD1RE_0LE---_1RF0LB_0RA1RG_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_17266_11 : ~halts (TM_from_str "1RB1RG_0RC0LG_1RD---_0RE1RE_0LF0RE_0LA0RA_1LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RG_1LD---_0LE1LE_0RF0LE_0RA0LA_1RG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_17266_12 : ~halts (TM_from_str "1RB1RG_0RC0LG_1RD---_1LD1RE_0LF0RE_0LA0RA_1LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RG_1LD---_1RD1LE_0RF0LE_0RA0LA_1RG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17266_13 : ~halts (TM_from_str "1RB1RG_0RC0RA_0LD---_1LE0LA_1LF1LE_1RB0LB_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LA_0RD---_1RE0RA_1RF1RE_1LB0RB_0RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17266_14 : ~halts (TM_from_str "1RB1RG_0RC0RA_0LD1LC_1RE1RD_1RF0LC_1LE1RB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
