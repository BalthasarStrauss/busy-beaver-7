(* SBC7_15348.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15348) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_15348_00 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD0RE_0LA---_1RF---_1RA0RB_0LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B E [1] [0] [0;1] [0] [1;0;0;0] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_15348_01 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD0RF_0LE0LB_0RF1LC_0LA1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RG_1RD0LF_0RE0RB_0LF1RC_0RA1LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15348_02 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD0RF_0LE0LB_0RF1LC_0LA1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RG_1RD0LF_0RE0RB_0LF1RC_0RA1LF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_15348_03 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD0RF_0LE0LB_1RB1LC_0LA1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RG_1RD0LF_0RE0RB_1LB1RC_0RA1LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15348_04 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD0RF_0LE0LB_1RB1LC_0LA1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RG_1RD0LF_0RE0RB_1LB1RC_0RA1LF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15348_05 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD0RF_0LE0RE_0RF1LC_0LA1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RG_1RD0LF_0RE0LE_0LF1RC_0RA1LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15348_06 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD0RF_0LE0RE_1RB1LC_0LA1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RG_1RD0LF_0RE0LE_1LB1RC_0RA1LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15348_07 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD0RF_0LE1LB_0RF1LC_0LA1RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RG_1RD0LF_0RE1RB_0LF1RC_0RA1LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15348_08 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD0RF_0LE1LB_1RB1LC_0LA1RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RG_1RD0LF_0RE1RB_1LB1RC_0RA1LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15348_09 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD0RF_0LE1LD_0RF1LC_0LA1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RG_1RD0LF_0RE1RD_0LF1RC_0RA1LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15348_10 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD0RF_0LE1LD_1RB1LC_0LA1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RG_1RD0LF_0RE1RD_1LB1RC_0RA1LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_15348_11 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD0LA_1RE0RB_1LF0LA_0LE1RF_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15348_12 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD0RE_0LA0RG_1LF---_0LD0RC_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15348_13 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD0RE_0LA0RG_1LF---_0LD0RC_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15348_14 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD0RE_0LA0RG_1LF---_0LD0RC_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
