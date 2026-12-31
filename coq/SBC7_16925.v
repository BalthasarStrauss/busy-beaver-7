(* SBC7_16925.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16925) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_16925_00 : ~halts (TM_from_str "1RB1RE_0LC0LF_1LE0LD_1LB1RG_0RA0RD_0RC0RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B C E [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16925_01 : ~halts (TM_from_str "1RB1RE_0LC0LF_1LF1RD_0RE---_1LF1RA_0LA0RG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16925_02 : ~halts (TM_from_str "1RB1RE_0LC0LF_1RE1LD_1LB0LG_0RA1RF_0LC1LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RF_1LE1RD_1RB0RG_0LA1LF_0RC1RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16925_03 : ~halts (TM_from_str "1RB1RE_0LC0LF_1RE1LD_1LB0RA_0RA1RB_0LC1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RF_1LE1RD_1RB0LA_0LA1LB_0RC1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16925_04 : ~halts (TM_from_str "1RB1RE_0LC0LF_1RE1LD_1LB0RA_0RA1RF_0LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RF_1LE1RD_1RB0LA_0LA1LF_0RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16925_05 : ~halts (TM_from_str "1RB1RE_0LC0LF_1RE1LD_1LB0RA_0RA1RF_0LC1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RF_1LE1RD_1RB0LA_0LA1LF_0RC1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16925_06 : ~halts (TM_from_str "1RB1RE_0LC0LG_0LA1RD_0RE0LF_1LC1RA_---1LC_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16925_07 : ~halts (TM_from_str "1RB1RE_0LC0LG_0RA1LD_0LE0RF_1RC0LC_0LB0RC_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16925_08 : ~halts (TM_from_str "1RB1RE_0LC0LG_0RA1LD_0LE0RF_1RC0RF_0LB0RC_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16925_09 : ~halts (TM_from_str "1RB1RE_0LC0LG_0RA1LD_0LE1LA_1RC0RF_0LB0RC_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16925_10 : ~halts (TM_from_str "1RB1RE_0LC0LG_0RD0RB_1RE0RA_1LF0RD_1LB1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_0LD0LB_1LE0LA_1RF0LD_1RB1RE_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16925_11 : ~halts (TM_from_str "1RB1RE_0LC0LG_0RD1RD_0RE---_1LF1RA_0LA0RB_1LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16925_12 : ~halts (TM_from_str "1RB1RE_0LC0LG_1LD1LB_1RE1LG_1LC0RF_0RA---_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1RD1RB_1LE1RG_1RC0LF_0LA---_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [0] [0] [1;0;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16925_13 : ~halts (TM_from_str "1RB1RE_0LC0LG_1LD1LC_1LE0LB_0RA0RF_1RD1LE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1RD1RC_1RE0RB_0LA0LF_1LD1RE_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_16925_14 : ~halts (TM_from_str "1RB1RE_0LC0LG_1LE1LD_1LB0LF_1RF0RC_0RA0RF_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;1;1;0;0] [1;1;1;0;0] [0;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.
