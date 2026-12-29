(* BSIM7_6859.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6859) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=201353163905 ops=222970162 p=4 *)
Lemma bsim_6859_00 : halts (TM_from_str "1RB0RA_1LC---_1LD1RC_0LA0LE_1LG1RF_0RE0RA_0LD0LG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 222970178). vm_cast_no_check (eq_refl (Some true)). Qed.
