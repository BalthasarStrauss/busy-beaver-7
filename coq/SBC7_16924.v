(* SBC7_16924.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16924) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16924_00 : ~halts (TM_from_str "1RB1RE_0LC0LD_1LD0LC_0RA1LE_0RF0LF_1RD1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RD_1RD0RC_0LA1RE_0LF0RF_1LD1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B D [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16924_01 : ~halts (TM_from_str "1RB1RE_0LC0LD_1LD0LC_0RA1LG_0RF0LD_1RD---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RD_1RD0RC_0LA1RG_0LF0RD_1LD---_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B D [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16924_02 : ~halts (TM_from_str "1RB1RE_0LC0LD_1LD0LC_0RA1LG_0RF1LB_1RD---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RD_1RD0RC_0LA1RG_0LF1RB_1LD---_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B D [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16924_03 : ~halts (TM_from_str "1RB1RE_0LC0LD_1LD0LC_0RA1LG_0RF1RG_1RD---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RD_1RD0RC_0LA1RG_0LF1LG_1LD---_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B D [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16924_04 : ~halts (TM_from_str "1RB1RE_0LC0LD_1RD0RB_1LE1RA_0LG1RF_---0RD_1RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16924_05 : ~halts (TM_from_str "1RB1RE_0LC0LD_1RD1LB_0RA0LG_1LA0RF_1RC0RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16924_06 : ~halts (TM_from_str "1RB1RE_0LC0LD_1RD1RD_0LE---_1LG0RF_1RE0RA_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RD_1LD1LD_0RE---_1RG0LF_1LE0LA_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_16924_07 : ~halts (TM_from_str "1RB1RE_0LC0LD_1RE0LD_1LB0RE_1RF1RB_0RD0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16924_08 : ~halts (TM_from_str "1RB1RE_0LC0LF_---1RD_0RE---_1LF1RA_0LA0RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16924_09 : ~halts (TM_from_str "1RB1RE_0LC0LF_0LA1RD_0RE0LD_1LC1RA_0RE0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16924_10 : ~halts (TM_from_str "1RB1RE_0LC0LF_0LA1RD_0RE0LD_1LC1RA_0RG0RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16924_11 : ~halts (TM_from_str "1RB1RE_0LC0LF_0LA1RD_0RE1LF_1LC1RA_---0RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16924_12 : ~halts (TM_from_str "1RB1RE_0LC0LF_0RG1LD_1LE0LG_1RF---_1RC0LB_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G F [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_16924_13 : ~halts (TM_from_str "1RB1RE_0LC0LF_1LE0LD_1LB1RA_0RA0RD_0RG0RF_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G E [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_16924_14 : ~halts (TM_from_str "1RB1RE_0LC0LF_1LE0LD_1LB1RA_0RA0RD_0RG0RF_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G E [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
