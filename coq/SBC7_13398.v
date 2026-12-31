(* SBC7_13398.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13398) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13398_00 : ~halts (TM_from_str "1RB0LC_0LC0RD_1RD1LB_0RE0LE_1LB1RF_0RB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13398_01 : ~halts (TM_from_str "1RB0LC_0LC0RE_0LA1LD_1RB0LF_0RF---_0RG0LE_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LE_0RA1RD_1LB0RF_0LF---_0LG0RE_1RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C F [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_13398_02 : ~halts (TM_from_str "1RB0LC_0LC0RE_0RE1RD_1LA1LG_1RF---_1LC1RG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_13398_03 : ~halts (TM_from_str "1RB0LC_0LC0RE_0RE1RD_1LA1LG_1RF---_1LG1RG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13398_04 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA0RD_1LA0RF_1RD0LC_0RB0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13398_05 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA0RD_1LA0RF_1RD0LC_0RB1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13398_06 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA0RD_1LA0RF_1RD0LD_0RB0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13398_07 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA0RD_1LA0RF_1RD0LF_0RB0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13398_08 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA0RD_1LB---_1RF0LG_1RB0RG_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13398_09 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA0RD_1LE---_1RF---_1LA0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13398_10 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA0RD_1LE---_1RF---_1LA0RG_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13398_11 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA0RD_1LE---_1RF---_1LG0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13398_12 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA0RD_1LE0LC_0LF---_0RG1RF_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13398_13 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA0RD_1LE0LC_1RF---_1LD0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13398_14 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA0RD_1LE0LC_1RF---_1LD0RG_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
