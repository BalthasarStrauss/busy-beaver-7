(* SBC7_14105.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14105) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14105_00 : ~halts (TM_from_str "1RB0LF_0LC---_0LA0RD_1RE1LB_1LA0RD_1LG1LE_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0RA0LD_1LE1RB_1RA0LD_1RG1RE_1LE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14105_01 : ~halts (TM_from_str "1RB0LF_0LC---_0LA0RD_1RE1LE_1RF1RC_1LG0RA_1LD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E B [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14105_02 : ~halts (TM_from_str "1RB0LF_0LC---_0LA0RD_1RE1RC_1RF1RC_1LG0RA_1LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E B [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14105_03 : ~halts (TM_from_str "1RB0LF_0LC---_0LA1LD_1RE1LD_1RG1RF_1LC0RE_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14105_04 : ~halts (TM_from_str "1RB0LF_0LC---_0LA1RD_0RE0RG_1LC1RE_0RE0LC_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14105_05 : ~halts (TM_from_str "1RB0LF_0LC---_0LA1RD_0RE0RG_1LC1RE_0RE0LC_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14105_06 : ~halts (TM_from_str "1RB0LF_0LC---_0LE0RD_1RE0RC_1LF0RG_1RC1LC_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0RE0LD_1LE0LC_1RF0LG_1LC1RC_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14105_07 : ~halts (TM_from_str "1RB0LF_0LC---_0LE0RD_1RE0RD_1LF0RG_1RC1LC_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0RE0LD_1LE0LD_1RF0LG_1LC1RC_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14105_08 : ~halts (TM_from_str "1RB0LF_0LC---_0LE0RD_1RE1LD_1LF0RG_1RC1LC_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0RE0LD_1LE1RD_1RF0LG_1LC1RC_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14105_09 : ~halts (TM_from_str "1RB0LF_0LC---_0LE0RD_1RE1RC_1LF0RG_1RC1LC_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0RE0LD_1LE1LC_1RF0LG_1LC1RC_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14105_10 : ~halts (TM_from_str "1RB0LF_0LC---_0LE0RD_1RE1RC_1LF0RG_1RC1LC_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0RE0LD_1LE1LC_1RF0LG_1LC1RC_1LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14105_11 : ~halts (TM_from_str "1RB0LF_0LC---_0LF0LD_0RE1LC_1RA1RF_1RG1LC_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14105_12 : ~halts (TM_from_str "1RB0LF_0LC---_0RD1RC_1LE1RG_0LA0RC_0RB0LF_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14105_13 : ~halts (TM_from_str "1RB0LF_0LC---_0RF0RD_0LE0RA_1RC1LD_1LG1RE_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_14105_14 : ~halts (TM_from_str "1RB0LF_0LC---_0RF1LD_1RE0LG_1RC0RD_1LG0RB_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0LF1RD_1LE0RG_1LC0LD_1RG0LB_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.
