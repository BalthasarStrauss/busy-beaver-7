(* SBC7_16692.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16692) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16692_00 : ~halts (TM_from_str "1RB1RC_0LC0RE_0LE0RD_1LB---_1RF0RG_1RA0RA_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16692_01 : ~halts (TM_from_str "1RB1RC_0LC0RE_0LE0RD_1LB---_1RF1RG_1RA0RA_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16692_02 : ~halts (TM_from_str "1RB1RC_0LC0RE_0RD1LD_1LA0RF_1LB1RC_0RE0LG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16692_03 : ~halts (TM_from_str "1RB1RC_0LC0RE_0RF0LD_0RE0LD_1LF1RC_1LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16692_04 : ~halts (TM_from_str "1RB1RC_0LC0RE_0RF0LD_0RE0RG_1LF1RC_1LA0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16692_05 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LA0LD_0RE0LD_1RF---_1LG0RG_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16692_06 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LA0LD_0RE1RB_1RF---_1LG0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=011001 d1a=- *)
Lemma sbc7_16692_07 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LA1LD_0RA0LB_1RF---_0RG1RD_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_16692_08 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LA1LD_0RA0LB_1RF---_0RG1RD_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_16692_09 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LA1LD_0RA0LB_1RF---_1RG1RD_0LF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=011001 d1a=- *)
Lemma sbc7_16692_10 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LA1LD_0RA0LB_1RF---_1RG1RD_0LG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_16692_11 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LA1LD_0RA0LB_1RF---_1RG1RD_0LG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_16692_12 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LA1LD_0RA0LB_1RF---_1RG1RD_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_16692_13 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LA1LD_0RA0LB_1RF---_1RG1RG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_16692_14 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LE1LD_0RA---_1RF0LB_0RG0RG_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.
