(* BSIM7_13564.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13564) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110562015244 ops=20904744 p=12 *)
Lemma bsim_13564_00 : halts (TM_from_str "1RB0RG_1RC0LE_1RD1LE_1LB1LA_1LF1RE_---1LD_1LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20904760). vm_cast_no_check (eq_refl (Some true)). Qed.
