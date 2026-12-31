(* SBC7_13466.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13466) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13466_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1RG_0LB0RE_1RF---_1LG0RC_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13466_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1RG_0LB0RE_1RF---_1RG0RC_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13466_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1RG_0LB0RE_1RF---_1RG0RC_0RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13466_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1RG_0LB0RE_1RF---_1RG0RC_0RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13466_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1RG_0LB0RE_1RF---_1RG0RC_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13466_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1RG_0LB1RD_1RF---_1LG0RC_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13466_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1RG_0LB1RD_1RF---_1RG0RC_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13466_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1RG_0LB1RD_1RF---_1RG0RC_0RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13466_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1RG_0LB1RD_1RF---_1RG0RC_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13466_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD---_1LB0LG_1LG0LF_0RA1RG_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD---_1RB0RG_1RG0RF_0LA1LG_1LE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_13466_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LB_0RB0LB_1RF1RG_0LE0RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_13466_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LB_0RB0LG_1RF0LG_1RB0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_13466_12 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LB_0RB1RG_1RF0LB_1RB0RD_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13466_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LB_1RB0LC_1RF1RD_0LE0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13466_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LB_1RB0RF_1RD0LB_0RB0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
