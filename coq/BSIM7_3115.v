(* BSIM7_3115.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3115) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80418739239431 ops=37427754 p=12 *)
Lemma bsim_3115_00 : halts (TM_from_str "1RB0LF_1LC1RD_1LG1LA_0RA0LE_---0LC_0LE0LC_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37427770). vm_cast_no_check (eq_refl (Some true)). Qed.
