(* SBC7_15409.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15409) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15409_00 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE1RD_1LA0LD_1RF0RA_1RG1RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15409_01 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LF0RD_1RE0LC_1LF0RG_1LD1LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_1RF0LD_1LE0RC_1RF0LG_1RD1RF_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15409_02 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LG0RD_1LE0RE_0LF---_1RA0LC_1RG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_15409_03 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LG1RD_0RE---_1LF1RF_0LA0RB_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_1RG1LD_0LE---_1RF1LF_0RA0LB_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F C [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15409_04 : ~halts (TM_from_str "1RB1LC_0LC0RF_1RD1LC_---0LE_0RB1LA_1RG1RB_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_15409_05 : ~halts (TM_from_str "1RB1LC_0LC0RG_0LA1RD_0RE0LF_1LF1RA_0RA0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15409_06 : ~halts (TM_from_str "1RB1LC_0LC0RG_0LD0RC_0RE0LF_0LF---_1LA1LD_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LG_0RD0LC_0LE0RF_0RF---_1RA1RD_1LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15409_07 : ~halts (TM_from_str "1RB1LC_0LC0RG_0LD1LB_1RD1RE_0RF0RB_1RA0RD_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=011010 d1a=01 *)
Lemma sbc7_15409_08 : ~halts (TM_from_str "1RB1LC_0LC0RG_0LE0RD_1LC1RF_0LF1RG_1RA0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D B [0] [0] [1;0;0] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15409_09 : ~halts (TM_from_str "1RB1LC_0LC0RG_0RE1RD_1LA0RE_0RF0LB_0LD0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15409_10 : ~halts (TM_from_str "1RB1LC_0LC0RG_0RE1RD_1LA0RE_0RF0LE_0LD0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15409_11 : ~halts (TM_from_str "1RB1LC_0LC0RG_0RE1RD_1LA0RF_0LD0LF_0RB0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15409_12 : ~halts (TM_from_str "1RB1LC_0LC0RG_1LD1RD_1RE0LA_0RF0RF_1LF1RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15409_13 : ~halts (TM_from_str "1RB1LC_0LC0RG_1LE1RD_0RC0LB_0RE1LF_0LA1LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LG_1RE1LD_0LC0RB_0LE1RF_0RA1RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15409_14 : ~halts (TM_from_str "1RB1LC_0LC0RG_1LE1RD_0RC1LF_0LA0LD_---0RB_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LG_1RE1LD_0LC1RF_0RA0RD_---0LB_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
