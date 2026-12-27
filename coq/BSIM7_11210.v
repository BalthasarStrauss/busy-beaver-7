(* BSIM7_11210.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11210) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1577148085165 ops=46572502 p=12 *)
Lemma bsim_11210_00 : halts (TM_from_str "1RB0LE_1LB1LC_1LD0RA_0LE0LG_1RF0LA_0RC1LF_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46572518). vm_cast_no_check (eq_refl (Some true)). Qed.
