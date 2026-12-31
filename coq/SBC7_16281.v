(* SBC7_16281.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16281) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16281_00 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LA1RD_---0RB_0LF0RB_0RB0LC_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_0RA1LD_---0LB_0RF0LB_0LB0RC_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16281_01 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LA1RD_---0RB_0LF0RG_0RB0LC_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_0RA1LD_---0LB_0RF0LG_0LB0RC_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16281_02 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LA1RD_---0RB_0LF1LF_0RB0LC_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_0RA1LD_---0LB_0RF1RF_0LB0RC_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16281_03 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LA1RD_---0RB_0LF1LF_0RB0LC_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_0RA1LD_---0LB_0RF1RF_0LB0RC_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16281_04 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LA1RD_---0RE_0LF0RG_0RB0LC_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_0RA1LD_---0LE_0RF0LG_0LB0RC_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16281_05 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LA1RD_---0RE_0LF1LF_0RB0LC_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_0RA1LD_---0LE_0RF1RF_0LB0RC_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16281_06 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LA1RD_---0RE_0LF1LF_0RB0LC_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_0RA1LD_---0LE_0RF1RF_0LB0RC_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16281_07 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LA1RD_---0RE_0LF1LF_0RB0LG_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_0RA1LD_---0LE_0RF1RF_0LB0RG_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16281_08 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LA1RD_---0RE_0LF1RB_0RB0LC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_0RA1LD_---0LE_0RF1LB_0LB0RC_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16281_09 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LA1RD_---0RE_0LF1RB_0RB0LC_1LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_0RA1LD_---0LE_0RF1LB_0LB0RC_1RG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16281_10 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LA1RD_0RB0RB_0LF---_1LB0LG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_0RA1LD_0LB0LB_0RF---_1RB0RG_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16281_11 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LD0LD_1LE0LD_1LF---_0LG0LB_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_0RD0RD_1RE0RD_1RF---_0RG0RB_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0110 d1a=- *)
Lemma sbc7_16281_12 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LE0RD_---0RC_0LF0RE_1LA0RC_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_0RE0LD_---0LC_0RF0LE_1RA0LC_1LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [1;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_16281_13 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LF1LD_0RE---_0LC0RA_1LA0LC_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_0RF1RD_0LE---_0RC0LA_1RA0RC_1LE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A F [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_16281_14 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LF1LD_0RE---_0LC0RA_1LA0LC_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_0RF1RD_0LE---_0RC0LA_1RA0RC_1LE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A F [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.
