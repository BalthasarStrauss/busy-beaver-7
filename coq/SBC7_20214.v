(* SBC7_20214.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20214) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20214_00 : ~halts (TM_from_str "1RB1RE_0RC0LE_1RD1RG_1LB1RE_1LF0LE_0LA0RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20214_01 : ~halts (TM_from_str "1RB1RE_0RC0LE_1RD1RG_1LB1RE_1LF0RD_0LA0RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20214_02 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD0RD_0LA1RB_0LE1LC_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RF_1RD0LD_0RA1LB_0RE1RC_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20214_03 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD0RD_0LA1RB_0LE1LC_0LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RF_1RD0LD_0RA1LB_0RE1RC_0RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_20214_04 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RA_0LA0LB_0LD---_0RG1RF_0RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_20214_05 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RA_0LA0LB_0LD---_0RG1RF_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_20214_06 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RA_0LA0LB_0LD---_0RG1RF_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A G [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20214_07 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RA_0LA1RE_0LB0RG_0RC1LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20214_08 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RA_0LA1RE_0LB0RG_0RC1LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20214_09 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RA_0LA1RE_0LB0RG_0RE1LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20214_10 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RA_0LA1RG_0LB---_0RC1LD_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20214_11 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RA_0LA1RG_0LB---_0RC1LD_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20214_12 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RA_0LA1RG_0LB---_0RE1LD_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20214_13 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RG_0LA0RB_0LB---_0RE1RD_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_20214_14 : ~halts (TM_from_str "1RB1RE_0RC0LF_1RD1LG_0LA0LF_1LB0LC_1LA0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RF_1LD1RG_0RA0RF_1RB0RC_1RA0LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G F [1] [1] [0;0;1] [1] [0;0;0;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1] [0;1;0;1] 15000%N. Qed.
