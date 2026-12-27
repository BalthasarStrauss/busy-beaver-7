(* BSIM7_10849.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10849) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=859961585703340 ops=45599756 p=9 *)
Lemma bsim_10849_00 : halts (TM_from_str "1RB1RG_1LC1RA_0LE0LD_1RC0LF_0RA1LC_---0LA_1RE0LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 45599772). vm_cast_no_check (eq_refl (Some true)). Qed.
