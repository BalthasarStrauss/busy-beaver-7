(* BSIM7_2243.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2243) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=124808914819 ops=31438399 p=12 *)
Lemma bsim_2243_00 : halts (TM_from_str "1RB1RC_1LA1RA_---0LD_1LF0LE_1RD1RF_0RE0LG_1LA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31438415). vm_cast_no_check (eq_refl (Some true)). Qed.
