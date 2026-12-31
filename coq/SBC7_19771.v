(* SBC7_19771.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19771) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19771_00 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LD0LC_1RA1RA_---0LF_0LG0LA_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RD0RC_1LA1LA_---0RF_0RG0RA_0LD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C A [1] [0] [0;1;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19771_01 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LD0LC_1RA1RA_---0LF_0LG0LA_0RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RD0RC_1LA1LA_---0RF_0RG0RA_0LD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C A [1] [0] [0;1;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19771_02 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LD0LC_1RA1RA_---0LF_0LG0LA_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RD0RC_1LA1LA_---0RF_0RG0RA_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19771_03 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LD0LC_1RA1RA_---0LF_1LG0LA_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RD0RC_1LA1LA_---0RF_1RG0RA_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19771_04 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LD0LC_1RA1RA_---0LF_1LG0LA_0RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RD0RC_1LA1LA_---0RF_1RG0RA_0LD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C A [1] [0] [0;1;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19771_05 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LD0LC_1RA1RA_---0LF_1LG0LA_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RD0RC_1LA1LA_---0RF_1RG0RA_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19771_06 : ~halts (TM_from_str "1RB1LE_1LC0RD_1RB1RD_1RB1LA_1LF0LG_0LB0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1LB1LD_1LB1RA_1RF0RG_0RB0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19771_07 : ~halts (TM_from_str "1RB1LE_1LC0RD_1RB1RD_1RB1LA_1LF1LG_0LB0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1LB1LD_1LB1RA_1RF1RG_0RB0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19771_08 : ~halts (TM_from_str "1RB1LE_1LC0RD_1RE0LD_0RE1RF_0LB0RA_0RG---_1LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19771_09 : ~halts (TM_from_str "1RB1LE_1LC0RD_1RE0LD_0RE1RF_1LF0RA_0RG---_1LG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19771_10 : ~halts (TM_from_str "1RB1LE_1LC0RD_1RE1LD_0RE0RF_0LB0RA_0LE0RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19771_11 : ~halts (TM_from_str "1RB1LE_1LC0RD_1RE1LD_0RE1RF_0LB0RA_1LF0RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19771_12 : ~halts (TM_from_str "1RB1LE_1LC0RD_1RE1LD_0RE1RF_0LB0RA_1LF0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19771_13 : ~halts (TM_from_str "1RB1LE_1LC0RD_1RG0LD_1RA0LE_0RF1RG_0LB---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19771_14 : ~halts (TM_from_str "1RB1LE_1LC0RE_---0LD_1LA1LF_1RF0LG_1RD0RA_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B F [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
