(* SBC7_14544.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14544) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14544_00 : ~halts (TM_from_str "1RB0RB_0LC1RE_1RG0RD_1LA---_0RF0RA_1RC0LG_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14544_01 : ~halts (TM_from_str "1RB0RB_0LC1RE_1RG0RD_1LA---_0RF0RA_1RC0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14544_02 : ~halts (TM_from_str "1RB0RB_0LC1RE_1RG1RD_1RE---_0RF0RA_1RC0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14544_03 : ~halts (TM_from_str "1RB0RB_0LC1RF_---1LD_0LE1LD_1RE1RF_0RG0RA_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_14544_04 : ~halts (TM_from_str "1RB0RB_0LC1RF_0LC1LD_1LE0LG_1RA0LD_1RE---_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LF_0RC1RD_1RE0RG_1LA0RD_1LE---_1RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14544_05 : ~halts (TM_from_str "1RB0RB_0LC1RF_0LD1LC_1RE1RF_1RD---_0RG0RA_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14544_06 : ~halts (TM_from_str "1RB0RB_0LC1RF_0LF1LD_0LE0RB_1LB---_0RG0RE_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14544_07 : ~halts (TM_from_str "1RB0RB_0LC1RF_0LF1LD_0LE1LC_1LB---_0RG0RE_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14544_08 : ~halts (TM_from_str "1RB0RB_0LC1RF_0LF1LD_0LE1LC_1LB---_0RG0RE_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14544_09 : ~halts (TM_from_str "1RB0RB_0LC1RF_0LF1LD_0LE1LF_1LB---_0RG0RE_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14544_10 : ~halts (TM_from_str "1RB0RB_0LC1RF_0LF1LD_0LE1LG_1LB---_0RG0RE_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14544_11 : ~halts (TM_from_str "1RB0RB_0LC1RF_0LF1LD_0LE1LG_1LB---_0RG0RE_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14544_12 : ~halts (TM_from_str "1RB0RB_0LC1RF_0LF1LD_0LE1RG_1LB---_0RG0RE_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14544_13 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA0RD_0LE---_1LF---_0LG0RG_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14544_14 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA0RD_0LE---_1LF1RC_0LG0RG_1LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
