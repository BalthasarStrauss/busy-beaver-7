(* SBC7_18482.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18482) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18482_00 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RD_1RB1LE_0RF0LC_0RB0LC_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18482_01 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RD_1RB1LE_0RF1LE_0RB0LC_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18482_02 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RD_1RG1LE_0RE0LF_1LA---_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18482_03 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LD0RA_0LE0LD_1RF1RC_0RB---_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18482_04 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LD0RA_0LE0LD_1RF1RC_0RG---_1RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18482_05 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RE_0LG0LC_1RF0LC_0RB---_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A E [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18482_06 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RE_0LG0LC_1RF0LC_0RB---_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A E [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18482_07 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RE_0LG0LC_1RF0LG_0RB---_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A E [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18482_08 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RE_0LG0LC_1RF0LG_0RB---_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A E [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18482_09 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LE0LE_1LA0LC_1RG0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A F [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18482_10 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LE0LE_1LA0LC_1RG0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A F [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18482_11 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LE0LE_1LA0LE_1RG0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A F [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18482_12 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LE0LE_1LA0LE_1RG0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A F [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18482_13 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LE1RD_1LA0LC_1RG0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A F [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18482_14 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LE1RD_1LA0LC_1RG0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A F [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.
