(* SBC7_20424.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20424) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20424_00 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD0RA_1RD0RB_0LF0RD_1LD0LF_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20424_01 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD0RA_1RF0LE_1LD0RF_0LG0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20424_02 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD0RA_1LE0LD_1RE0RB_0LD0RE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20424_03 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD0RA_1LE0LD_1RE0RB_0LD0RE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=110 d1=010 d1a=- *)
Lemma sbc7_20424_04 : ~halts (TM_from_str "1RB1RG_1RC1LF_1RD0LE_1RE---_1LB0RG_1LE0RC_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C G [1] [1] [1] [1] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20424_05 : ~halts (TM_from_str "1RB1RG_1RC1LF_1RD0RC_1LE0RB_0RA0LB_0RF0LG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_20424_06 : ~halts (TM_from_str "1RB1RG_1RC1LF_1RD0RG_1LE0RB_1RA0LB_0RF0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_20424_07 : ~halts (TM_from_str "1RB1RG_1RC1LG_0LC0RD_1RE1LE_0LF0RA_1LD0LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RG_0RC0LD_1LE1RE_0RF0LA_1RD0RF_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20424_08 : ~halts (TM_from_str "1RB1RG_1RC1LG_1LD0RA_1LE0LD_1RF0RB_---0RB_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20424_09 : ~halts (TM_from_str "1RB1RG_1RC1LG_1LD0RA_1LE0LD_1RF0RB_---0RB_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20424_10 : ~halts (TM_from_str "1RB1RG_1RC1LG_1LD0RA_1RE0LD_0LF0RB_---1LD_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20424_11 : ~halts (TM_from_str "1RB1RG_1RC1LG_1LD0RA_1RF0LE_1LD0LE_---0RB_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20424_12 : ~halts (TM_from_str "1RB1RG_1RC1RB_0LD0RA_0RB1RE_1LF0LC_1RC0LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20424_13 : ~halts (TM_from_str "1RB1RG_1RC1RB_0LD0RA_0RB1RE_1LF0LC_1RC0LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20424_14 : ~halts (TM_from_str "1RB1RG_1RC1RB_0LD0RA_0RF1RE_1LF0LC_1RC0LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
