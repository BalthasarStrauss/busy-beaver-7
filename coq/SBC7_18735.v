(* SBC7_18735.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18735) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18735_00 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LB1RA_1RE1RE_1LA1RB_0LG---_0LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_18735_01 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD0RA_0LB0LE_1RF0LC_0RG---_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [0] [1] [0;1;1;1] [0;1;1;0] [0;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_18735_02 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD0RA_0LB0LE_1RF0LC_0RG---_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [0] [1] [0;1;1;1] [0;1;1;0] [0;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18735_03 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD0RA_0RC1RE_---1LA_1LG0LF_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18735_04 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD0RA_0RC1RE_---1LF_1LG0LF_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18735_05 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD0RA_0RC1RE_---1LF_1RG0LF_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18735_06 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD1RG_0LG1LE_0RA0LF_1LD---_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18735_07 : ~halts (TM_from_str "1RB0LF_1RC0RD_1RD1LE_0RE0LA_1LB0RA_1LG---_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18735_08 : ~halts (TM_from_str "1RB0LF_1RC0RD_1RD1RA_1RE1LG_1LF0RC_1LA0LF_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_18735_09 : ~halts (TM_from_str "1RB0LF_1RC0RE_0LD0RG_0LE1LD_1RF1LE_0RA0LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_18735_10 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD1RE_0LE0RA_1LA0RB_0LG0LC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0;1;0] [0] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18735_11 : ~halts (TM_from_str "1RB0LF_1RC0RF_0LD---_1LA1LE_1LA0LD_1LE1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_0RD---_1RA1RE_1RA0RD_1RE1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18735_12 : ~halts (TM_from_str "1RB0LF_1RC0RF_0LD---_1RB1LE_1LA0LE_1LE1RG_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_0RD---_1LB1RE_1RA0RE_1RE1LG_0RG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18735_13 : ~halts (TM_from_str "1RB0LF_1RC0RF_0LD0LE_---1LC_1LA1RD_1LE1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_0RD0RE_---1RC_1RA1LD_1RE1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18735_14 : ~halts (TM_from_str "1RB0LF_1RC0RF_0LD0RA_0RB1RE_1LE0LA_0LD1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.
