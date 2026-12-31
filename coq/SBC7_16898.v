(* SBC7_16898.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16898) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16898_00 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD1LE_1RE0LC_1LD0RA_0RE0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_16898_01 : ~halts (TM_from_str "1RB1RD_1RC0RF_1RD0RC_1LE0RB_0LG0LB_0LE---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16898_02 : ~halts (TM_from_str "1RB1RD_1RC0RF_1RD0RD_1LA0LE_0LD0LF_0RB1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16898_03 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA1LE_0LC---_1RG0LF_0LB0RE_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LG_0RA1RE_0RC---_1LG0RF_0RB0LE_1RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16898_04 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD---_0RE1LE_1RA0LF_1LG0RD_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B A E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_16898_05 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD---_1RF0LE_1LG1LF_1LD0RA_0RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16898_06 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD0LA_0RG0LE_1LC1RF_0RE---_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G D [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16898_07 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD0RA_1LF1RE_0LA---_1RC0LD_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16898_08 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD0RA_1RE0LA_1LF---_1LB0LF_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16898_09 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD0RB_0RG0LE_1LC1RF_0RE---_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G D [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16898_10 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD0RB_0RG0LE_1LC1RF_0RE---_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G D [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_16898_11 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD0RD_1LA1RE_1LF1LC_---0LC_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C C B [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16898_12 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD0RG_0RG0LE_1LC1RF_0RE---_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G D [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_16898_13 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD1RA_1LF0RE_1LC0RB_1LB0RA_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C D [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16898_14 : ~halts (TM_from_str "1RB1RD_1RC0RG_0RD0RB_1RE0LE_1LA1RF_1LD---_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
