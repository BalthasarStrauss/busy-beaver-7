(* SBC7_16986.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16986) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16986_00 : ~halts (TM_from_str "1RB1RE_0RC0LE_0LD---_0LE0LG_1RF1LD_0RA0RG_0RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16986_01 : ~halts (TM_from_str "1RB1RE_0RC0LE_0LD---_0LE0LG_1RF1LD_0RA0RG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16986_02 : ~halts (TM_from_str "1RB1RE_0RC0LE_0LD---_0LE0LG_1RF1LD_0RA1LG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16986_03 : ~halts (TM_from_str "1RB1RE_0RC0LE_0LD1RA_0RE---_1LF0RG_0LA0RB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16986_04 : ~halts (TM_from_str "1RB1RE_0RC0LE_0LD1RA_0RE0LD_1LF0RG_0LA1RD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16986_05 : ~halts (TM_from_str "1RB1RE_0RC0LE_0RD0LF_1RE0RC_1LB0RF_0LA1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16986_06 : ~halts (TM_from_str "1RB1RE_0RC0LE_0RD0LF_1RE0RC_1LB0RG_0LA---_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C G [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16986_07 : ~halts (TM_from_str "1RB1RE_0RC0LE_0RD0LF_1RE0RG_1LB0RF_0LA1LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16986_08 : ~halts (TM_from_str "1RB1RE_0RC0LE_0RD0LF_1RE0RG_1LB0RF_0LA1RC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16986_09 : ~halts (TM_from_str "1RB1RE_0RC0LE_0RD0LF_1RE0RG_1LB0RF_0LA1RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16986_10 : ~halts (TM_from_str "1RB1RE_0RC0LE_0RD0LF_1RE0RG_1LB0RF_0LA1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16986_11 : ~halts (TM_from_str "1RB1RE_0RC0LE_0RD0LF_1RE0RG_1LB0RF_0LA1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16986_12 : ~halts (TM_from_str "1RB1RE_0RC0LE_0RD1RF_1RE0RC_1LB0RG_0LG---_0LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C G [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16986_13 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0LG_0LA0RB_0LF0RA_0LA1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0RG_0RA0LB_0RF0LA_0RA1RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16986_14 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0LG_0LA1RB_0LF0LD_0RD1LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0RG_0RA1LB_0RF0RD_0LD1RC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
