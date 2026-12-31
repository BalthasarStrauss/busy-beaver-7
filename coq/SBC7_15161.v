(* SBC7_15161.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15161) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15161_00 : ~halts (TM_from_str "1RB0RG_1LB0LC_1RD0LD_0RE0RF_0LA1RC_0LE---_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15161_01 : ~halts (TM_from_str "1RB0RG_1LB0LC_1RD0LD_0RE1RF_0LA1RC_0LG---_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15161_02 : ~halts (TM_from_str "1RB0RG_1LB0LC_1RD1RF_0RE0LA_0LA1RC_0LG---_0RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15161_03 : ~halts (TM_from_str "1RB0RG_1LB0LC_1RD1RF_0RE1LA_0LA1RC_0LA---_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15161_04 : ~halts (TM_from_str "1RB0RG_1LB0LC_1RD1RF_0RE1LA_0LA1RC_0LA---_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15161_05 : ~halts (TM_from_str "1RB0RG_1LB0RC_---1RD_0RB1RE_1RF0LG_0LA0RF_1LF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F E [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15161_06 : ~halts (TM_from_str "1RB0RG_1LB1LC_0LD0LF_1LE1RA_0RD---_0LA0RD_1LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_0RD0RF_1RE1LA_0LD---_0RA0LD_1RF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15161_07 : ~halts (TM_from_str "1RB0RG_1LB1LC_0LD0LF_1LE1RA_0RD---_0LA0RD_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_0RD0RF_1RE1LA_0LD---_0RA0LD_1RF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15161_08 : ~halts (TM_from_str "1RB0RG_1LB1LC_0RD0LF_---1LE_1RF1RA_0LA0RE_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_0LD0RF_---1RE_1LF1LA_0RA0LE_1RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_15161_09 : ~halts (TM_from_str "1RB0RG_1LB1LC_1LD0LD_1LE0RE_1RF0LC_---0RG_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1RD0RD_1RE0LE_1LF0RC_---0LG_1RG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_15161_10 : ~halts (TM_from_str "1RB0RG_1LB1LC_1LD0LD_1LE0RE_1RF0LC_---1LG_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1RD0RD_1RE0LE_1LF0RC_---1RG_1RG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15161_11 : ~halts (TM_from_str "1RB0RG_1LB1LC_1LD0LE_1RC0RG_0LA0LF_0RD---_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1RD0RE_1LC0LG_0RA0RF_0LD---_1RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15161_12 : ~halts (TM_from_str "1RB0RG_1LB1LC_1LD0LE_1RC1LF_0LA1RC_0RA---_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1RD0RE_1LC1RF_0RA1LC_0LA---_1RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15161_13 : ~halts (TM_from_str "1RB0RG_1LB1LC_1LD0LF_1LE0RG_0RF---_0LA1RC_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1RD0RF_1RE0LG_0LF---_0RA1LC_1RF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15161_14 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD0LF_---0RE_---1RA_0LA0RC_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1LD0RF_---0LE_---1LA_0RA0LC_1RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
